theory Wronskian_Root_Orders
  imports "HOL-Computational_Algebra.Fundamental_Theorem_Algebra"
    "HOL-Computational_Algebra.Polynomial_Factorial"
begin

text \<open>Polynomial Wronskian scalar-ratio theorem via \<^verbatim>\<open>Euclidean_Algorithm\<close>, reduced root-
order ratios, derivative bracket roots, and low-root complex factorizations.\<close>

section \<open>Diagonal Cut Factorization\<close>

text \<open>Scalar polynomial factorization for diagonal cuts of homogeneous companions.\<close>

lemma complex_polynomial_two_root_factorization:
 fixes p::"complex poly"
 assumes nonzero: "p\<noteq>0" and root_bound: "card(set_mset(proots p))\<le>2"
 shows "(\<exists>lam::complex. lam\<noteq>0 \<and> p=[:lam:]) \<or>
 (\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and>
 p=[:lam:]*[:-alpha,1:]^k) \<or>
 (\<exists>lam alpha beta::complex. \<exists>u v::nat.
 lam\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>u \<and> 1\<le>v \<and>
 p=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v)"
proof -
 let ?S="set_mset(proots p)"
 have finite_roots: "finite ?S" by simp
 have roots_eq: "?S={z. poly p z=0}" using nonzero by auto
 have leading: "lead_coeff p\<noteq>0" using nonzero by simp
 have decomposition: "p=[:lead_coeff p:]*(\<Prod>z\<in>?S. [:-z,1:]^order z p)"
   using complex_poly_decompose[of p] by (simp add: roots_eq)
 have multiplicity: "1\<le>order z p" if "z\<in>?S" for z
   using that nonzero by (auto simp: roots_eq order_root)
 show ?thesis
 proof (cases "?S={}")
   case True
   have shape: "p=[:lead_coeff p:]" using decomposition by (simp only: True prod.empty mult_1_right)
   show ?thesis using leading shape by blast
 next
   case False
   have card_positive: "0<card ?S"
     by (rule iffD2[OF card_gt_0_iff]) (rule conjI[OF False finite_roots])
   show ?thesis
   proof (cases "card ?S=1")
     case True
     obtain alpha where shape_set: "?S={alpha}" using True by (auto simp: card_Suc_eq)
     have alpha: "alpha\<in>?S" using shape_set by simp
     have shape: "p=[:lead_coeff p:]*[:-alpha,1:]^order alpha p"
       using decomposition by (simp add: shape_set prod.insert prod.empty)
     show ?thesis using leading multiplicity[OF alpha] shape by blast
   next
     case False
     have card_two: "card ?S=Suc(Suc 0)" using root_bound card_positive False by arith
     obtain alpha T where alpha: "alpha\<notin>T" and set_shape: "?S=insert alpha T"
       and card_T: "card T=Suc 0"
       using card_eq_SucD[OF card_two] by blast
     obtain beta where T_shape: "T={beta}" using card_T by (auto simp: card_Suc_eq)
     have different: "alpha\<noteq>beta" using alpha T_shape by simp
     have alpha_member: "alpha\<in>?S" and beta_member: "beta\<in>?S"
       using set_shape T_shape by simp_all
     have shape: "p=[:lead_coeff p:]*[:-alpha,1:]^order alpha p*[:-beta,1:]^order beta p"
       using decomposition by (simp add: set_shape T_shape different mult.assoc)
     show ?thesis using leading different multiplicity[OF alpha_member]
       multiplicity[OF beta_member] shape by blast
   qed
 qed
qed

section \<open>Root Order Ratio\<close>

lemma native_reduced_root_order_cross:
 fixes wP wQ::int and d n M N::nat
 assumes positive: "0<wP"
 and weights: "wQ*int d=wP*int n"
 and roots: "wQ*int M=wP*int N"
 shows "n*M=d*N"
proof -
 have left: "(wQ*int d)*int M=(wP*int n)*int M"
   by (rule arg_cong[OF weights])
 have right: "(wQ*int M)*int d=(wP*int N)*int d"
   by (rule arg_cong[OF roots])
 have factor: "wP*(int n*int M)=wP*(int d*int N)"
   proof -
   have "wP*(int n*int M)=(wP*int n)*int M" by algebra
   also have "...=(wQ*int d)*int M" by (rule left[symmetric])
   also have "...=(wQ*int M)*int d" by algebra
   also have "...=(wP*int N)*int d" by (rule right)
   also have "...=wP*(int d*int N)" by algebra
   finally show ?thesis .
 qed
 have nz: "wP\<noteq>0" using positive by arith
 have cross: "int n*int M=int d*int N"
   by (rule iffD1[OF mult_left_cancel[OF nz] factor])
 have "int(n*M)=int(d*N)" using cross by (simp only: of_nat_mult)
 then show ?thesis by (simp only: of_nat_eq_iff)
qed

lemma reduced_ratio_root_orders_divide:
 fixes wP wQ::int and d n M N::nat
 assumes positive: "0<wP"
 and weights: "wQ*int d=wP*int n"
 and roots: "wQ*int M=wP*int N"
 and cop: "coprime n d"
 shows "d dvd M \<and> n dvd N"
proof -
 have cross: "n*M=d*N"
   by (rule native_reduced_root_order_cross[OF positive weights roots])
 have dprod: "d dvd M*n"
 proof -
   have "M*n=d*N" using cross by (simp only: mult.commute)
   then show ?thesis by (metis dvd_triv_left)
 qed
 have nprod: "n dvd N*d"
 proof -
   have "N*d=n*M" using cross by (simp only: mult.commute)
   then show ?thesis by (metis dvd_triv_left)
 qed
 have dcop: "coprime d n" using cop by (simp only: coprime_commute)
 have dm: "d dvd M" using dprod dcop by (simp add: coprime_dvd_mult_left_iff)
 have nn: "n dvd N" using nprod cop by (simp add: coprime_dvd_mult_left_iff)
 show ?thesis by (rule conjI[OF dm nn])
qed

lemma reduced_ratio_root_orders_ge:
 fixes wP wQ::int and d n M N::nat
 assumes "0<wP" "wQ*int d=wP*int n" "wQ*int M=wP*int N"
 "coprime n d" "0<M" "0<N"
 shows "d\<le>M \<and> n\<le>N"
 using reduced_ratio_root_orders_divide[OF assms(1,2,3,4)] assms(5,6)
 by (auto intro: dvd_imp_le)

lemma reduced_ratio_root_orders_common_factor:
 fixes wP wQ::int and d n M N::nat
 assumes positive: "0<wP" and d: "0<d"
 and weights: "wQ*int d=wP*int n"
 and roots: "wQ*int M=wP*int N"
 and cop: "coprime n d" and M: "0<M"
 shows "\<exists>k::nat. 0<k \<and> M=d*k \<and> N=n*k"
proof -
 have divides: "d dvd M"
   using reduced_ratio_root_orders_divide[OF positive weights roots cop] by blast
 obtain k where mk: "M=d*k" using divides by (auto simp: dvd_def)
 have k: "0<k" using M mk by (cases k) auto
 have cross: "n*M=d*N"
   by (rule native_reduced_root_order_cross[OF positive weights roots])
 have factor: "d*(n*k)=d*N" using cross by (simp only: mk mult_ac)
 have dne: "d\<noteq>0" using d by arith
 have nk: "n*k=N" by (rule iffD1[OF mult_left_cancel[OF dne] factor])
 show ?thesis by (intro exI[of _ k]) (use k mk nk in auto)
qed

section \<open>Wronskian Ratio\<close>

text \<open>Wronskian scalar-ratio theorem over arbitrary fields of characteristic zero,
using B\'ezout coprimality via \<^theory>\<open>HOL-Computational_Algebra.Euclidean_Algorithm\<close>
without requiring a \<^class>\<open>field_gcd\<close> typeclass.\<close>

definition polynomial_wronskian :: "'k::field poly \<Rightarrow> 'k poly \<Rightarrow> 'k poly" where
  "polynomial_wronskian f g = f * pderiv g - pderiv f * g"

definition polynomial_is_coprime :: "'k::field poly \<Rightarrow> 'k poly \<Rightarrow> bool" where
  "polynomial_is_coprime f g \<longleftrightarrow> (\<exists>a b. a*f+b*g=1)"

interpretation wronskian_poly: 
  normalization_euclidean_semiring where zero = "0 :: 'a :: field poly"
    and one = 1 and plus = plus and minus = minus
    and times = times
    and normalize = "\<lambda>p. smult (inverse (lead_coeff p)) p"
    and unit_factor = "\<lambda>p. [:lead_coeff p:]"
    and euclidean_size = "\<lambda>p. if p = 0 then 0 else 2 ^ degree p"
    and divide = divide and modulo = modulo
  rewrites "dvd.dvd (times :: 'a poly \<Rightarrow> _) = Rings.dvd"
    and "comm_monoid_mult.prod_mset times 1 = prod_mset"
    and "comm_semiring_1.irreducible times 1 0 = irreducible"
    and "comm_semiring_1.prime_elem times 1 0 = prime_elem"
proof -
  show "dvd.dvd (times :: 'a poly \<Rightarrow> _) = Rings.dvd"
    by (simp add: dvd_dict)
  show "comm_monoid_mult.prod_mset times 1 = prod_mset"
    by (simp add: prod_mset_dict)
  show "comm_semiring_1.irreducible times 1 0 = irreducible"
    by (simp add: irreducible_dict)
  show "comm_semiring_1.prime_elem times 1 0 = prime_elem"
    by (simp add: prime_elem_dict)
  show "class.normalization_euclidean_semiring divide plus minus (0 :: 'a poly) times 1
    modulo (\<lambda>p. if p = 0 then 0 else 2 ^ degree p)
    (\<lambda>p. [:lead_coeff p:]) (\<lambda>p. smult (inverse (lead_coeff p)) p)"
  proof (standard, fold dvd_dict)
    fix p :: "'a poly"
    show "[:lead_coeff p:] * smult (inverse (lead_coeff p)) p = p"
      by (cases "p = 0") simp_all
  next
    fix p :: "'a poly" assume "is_unit p"
    then show "[:lead_coeff p:] = p"
      by (elim is_unit_polyE) (auto simp: monom_0 one_poly_def field_simps)
  next
    fix p :: "'a poly" assume "p \<noteq> 0"
    then show "is_unit [:lead_coeff p:]"
      by (simp add: is_unit_pCons_iff)
  next
    fix a b :: "'a poly" assume "is_unit a"
    thus "[:lead_coeff (a * b):] = a * [:lead_coeff b:]"
      by (auto elim!: is_unit_polyE)
  qed (auto simp: lead_coeff_mult Rings.div_mult_mod_eq intro!: degree_mod_less' degree_mult_right_le)
qed

interpretation wronskian_poly_gcd:
  euclidean_ring_gcd where zero = "0 :: 'a :: field poly"
    and one = 1 and plus = plus and minus = minus and uminus = uminus
    and times = times
    and normalize = "\<lambda>p. smult (inverse (lead_coeff p)) p"
    and unit_factor = "\<lambda>p. [:lead_coeff p:]"
    and euclidean_size = "\<lambda>p. if p = 0 then 0 else 2 ^ degree p"
    and divide = divide and modulo = modulo
    and gcd = wronskian_poly.gcd and lcm = wronskian_poly.lcm
    and Gcd = wronskian_poly.Gcd and Lcm = wronskian_poly.Lcm
  by unfold_locales (simp_all add: wronskian_poly.normalization_euclidean_semiring_axioms)

definition polynomial_gcd :: "'k::field poly \<Rightarrow> 'k poly \<Rightarrow> 'k poly" where
  "polynomial_gcd = Euclidean_Algorithm.normalization_euclidean_semiring.gcd
    0 modulo (\<lambda>p. smult (inverse (lead_coeff p)) p)"

lemma coprime_wronskian_zero_scalar_ratio:
  fixes f g :: "'k::field_char_0 poly"
  assumes g_nonzero: "g \<noteq> 0" and relatively_prime: "polynomial_is_coprime f g"
    and zero: "polynomial_wronskian f g = 0"
  shows "\<exists>c::'k. f = [:c:] * g"
proof -
  obtain a b where bezout: "a*f+b*g=1"
    using relatively_prime unfolding polynomial_is_coprime_def by blast
  have equation: "f * pderiv g = pderiv f * g"
    using zero unfolding polynomial_wronskian_def by simp
  have f_derivative_identity: "pderiv f = f*(a*pderiv f+b*pderiv g)"
  proof -
    have "pderiv f = pderiv f*(a*f+b*g)" by (simp only: bezout mult_1_right)
    also have "... = a*f*pderiv f + b*(pderiv f*g)" by (simp add: algebra_simps)
    also have "... = a*f*pderiv f + b*(f*pderiv g)" by (simp only: equation)
    also have "... = f*(a*pderiv f+b*pderiv g)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have g_derivative_identity: "pderiv g = g*(a*pderiv f+b*pderiv g)"
  proof -
    have "pderiv g = pderiv g*(a*f+b*g)" by (simp only: bezout mult_1_right)
    also have "... = a*(f*pderiv g) + b*g*pderiv g" by (simp add: algebra_simps)
    also have "... = a*(pderiv f*g) + b*g*pderiv g" by (simp only: equation)
    also have "... = g*(a*pderiv f+b*pderiv g)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have f_derivative: "f dvd pderiv f" using f_derivative_identity unfolding dvd_def by blast
  have g_derivative: "g dvd pderiv g" using g_derivative_identity unfolding dvd_def by blast
  have f_degree: "degree f = 0" using f_derivative by simp
  have g_degree: "degree g = 0" using g_derivative by simp
  obtain a where f_constant: "f = [:a:]" using degree_eq_zeroE[OF f_degree] by blast
  obtain b where g_constant: "g = [:b:]" using degree_eq_zeroE[OF g_degree] by blast
  have b_nonzero: "b \<noteq> 0" using g_nonzero g_constant by simp
  show ?thesis
    by (rule exI[of _ "a / b"]) (simp add: f_constant g_constant b_nonzero)
qed

lemma wronskian_common_mul:
  fixes d f g :: "'k::field poly"
  shows "polynomial_wronskian (d * f) (d * g) = d ^ 2 * polynomial_wronskian f g"
  by (simp add: polynomial_wronskian_def pderiv_mult power2_eq_square algebra_simps)

lemma field_poly_gcd_bezout:
  fixes f g :: "'k::field poly"
  shows "\<exists>a b. a*f+b*g = polynomial_gcd f g"
  using wronskian_poly_gcd.bezout_coefficients_fst_snd[of f g]
  unfolding polynomial_gcd_def by blast

lemma polynomial_gcd_divides:
  fixes f g :: "'k::field poly"
  shows "polynomial_gcd f g dvd f \<and> polynomial_gcd f g dvd g"
  using wronskian_poly_gcd.gcd_dvd1[of f g] wronskian_poly_gcd.gcd_dvd2[of f g]
  by (simp add: polynomial_gcd_def dvd_dict)

lemma polynomial_wronskian_zero_scalar_ratio:
  fixes f g :: "'k::field_char_0 poly"
  assumes g_nonzero: "g \<noteq> 0" and zero: "polynomial_wronskian f g = 0"
  shows "\<exists>c::'k. f = [:c:] * g"
proof -
  let ?d = "polynomial_gcd f g"
  have divides_f: "?d dvd f" using polynomial_gcd_divides[of f g] by blast
  have divides_g: "?d dvd g" using polynomial_gcd_divides[of f g] by blast
  have d_nonzero: "?d \<noteq> 0" using divides_g g_nonzero by auto
  have f_factor: "?d * (f div ?d) = f" by (rule dvd_mult_div_cancel[OF divides_f])
  have g_factor: "?d * (g div ?d) = g" by (rule dvd_mult_div_cancel[OF divides_g])
  have quotient_nonzero: "g div ?d \<noteq> 0" using g_nonzero g_factor by auto
  obtain a b where bezout: "a*f+b*g=?d" using field_poly_gcd_bezout[of f g] by blast
  have quotient_coprime: "polynomial_is_coprime (f div ?d) (g div ?d)"
  proof -
    have factored: "?d*(a*(f div ?d)+b*(g div ?d)) = ?d*1"
    proof -
      have "?d*(a*(f div ?d)+b*(g div ?d)) = a*(?d*(f div ?d))+b*(?d*(g div ?d))"
        by (simp add: algebra_simps)
      also have "... = ?d*1" by (simp only: f_factor g_factor bezout mult_1_right)
      finally show ?thesis .
    qed
    have "a*(f div ?d)+b*(g div ?d)=1" using factored d_nonzero by simp
    then show ?thesis unfolding polynomial_is_coprime_def by blast
  qed
  have factored_zero: "?d ^ 2 * polynomial_wronskian (f div ?d) (g div ?d) = 0"
    using zero by (simp only: wronskian_common_mul[symmetric] f_factor g_factor)
  have quotient_zero: "polynomial_wronskian (f div ?d) (g div ?d) = 0"
    using factored_zero d_nonzero by simp
  obtain c where quotient_ratio: "f div ?d = [:c:] * (g div ?d)"
    using coprime_wronskian_zero_scalar_ratio[OF quotient_nonzero quotient_coprime quotient_zero]
      by blast
  have "f = ?d * (f div ?d)" using f_factor by simp
  also have "... = ?d * ([:c:] * (g div ?d))" by (simp only: quotient_ratio)
  also have "... = [:c:] * (?d * (g div ?d))" by (simp only: mult.assoc mult.left_commute)
  also have "... = [:c:] * g" by (simp only: g_factor)
  finally show ?thesis by blast
qed

section \<open>Diagonal Lowest Order\<close>

lemma diagonal_lowest_order_bracket_ne:
 fixes f g::"complex poly" and alpha beta::complex
 assumes m: "0<m" and beta: "beta\<noteq>0" and first: "coeff g m\<noteq>0"
 and low: "\<And>j. j<m \<Longrightarrow> coeff g j=0"
 and diagonal: "alpha=beta*of_nat m"
 shows "[:alpha:]*pderiv f*g-[:beta:]*f*pderiv g\<noteq>g"
proof
 assume equation: "[:alpha:]*pderiv f*g-[:beta:]*f*pderiv g=g"
 obtain k where mk: "m=Suc k" using m by (cases m) auto
 let ?X="[:0,1:]::complex poly"
 have derivative_X: "pderiv ?X=1" by (simp add: pderiv_pCons)
 have scalar: "smult c p=[:c:]*p" for c::complex and p::"complex poly" by simp
 have divides: "monom 1 (Suc k) dvd g"
   using low by (auto simp only: monom_1_dvd_iff' mk)
 obtain q where shape: "g=?X^Suc k*q"
   using divides by (auto simp: dvd_def monom_altdef)
 have monomial: "?X^Suc k=monom 1 (Suc k)" by (simp add: monom_altdef)
 have qzero: "coeff q 0\<noteq>0"
   using first
     by (simp only: mk shape monomial coeff_monom_mult less_irrefl if_False diff_self diff_self_eq_0
         mult_1_left; simp)
 have factor:
   "?X^k*([:alpha:]*?X*pderiv f*q-
     [:beta:]*([:of_nat(Suc k):]*f*q+?X*f*pderiv q))=?X^k*(?X*q)"
 proof -
   have dpower: "pderiv(?X^Suc k)=[:of_nat(Suc k):]*?X^k"
     by (simp only: pderiv_power_Suc derivative_X scalar mult_1_right)
   have expand: "?X^k*([:alpha:]*?X*pderiv f*q-
     [:beta:]*([:of_nat(Suc k):]*f*q+?X*f*pderiv q))=
     [:alpha:]*pderiv f*(?X^Suc k*q)-[:beta:]*f*pderiv(?X^Suc k*q)"
     by (simp only: pderiv_mult dpower; simp only: power_Suc; algebra)
   have right: "g=?X^k*(?X*q)" by (simp only: shape power_Suc; algebra)
   show ?thesis using equation by (simp only: expand shape[symmetric] right)
 qed
 have Xnz: "?X\<noteq>0" by simp
 have Xknz: "?X^k\<noteq>0" using Xnz by simp
 have reduced: "[:alpha:]*?X*pderiv f*q-
   [:beta:]*([:of_nat(Suc k):]*f*q+?X*f*pderiv q)=?X*q"
   by (rule iffD1[OF mult_left_cancel[OF Xknz] factor])
 have at_zero: "beta*of_nat(Suc k)*coeff f 0*coeff q 0=0"
   using arg_cong[where f="\<lambda>p. poly p 0", OF reduced]
   by (simp add: poly_0_coeff_0 coeff_mult_0 mult.assoc)
 have knz: "(of_nat(Suc k)::complex)\<noteq>0"
   by (simp only: of_nat_eq_0_iff Suc_not_Zero not_False_eq_True)
 have factors: "beta=0 \<or> (of_nat(Suc k)::complex)=0 \<or> coeff f 0=0 \<or> coeff q 0=0"
   using at_zero by (simp only: mult_eq_0_iff; blast)
 have fzero: "coeff f 0=0" using factors beta qzero knz by blast
 have Xdivides: "monom 1 1 dvd f"
   using fzero by (simp add: monom_1_dvd_iff')
 obtain t where tshape: "f=?X*t" using Xdivides by (auto simp: dvd_def monom_altdef)
 have factor2: "?X*([:alpha:]*(t+?X*pderiv t)*q-
   [:beta:]*([:of_nat(Suc k):]*t*q+?X*t*pderiv q))=?X*q"
 proof -
   have expand: "?X*([:alpha:]*(t+?X*pderiv t)*q-
     [:beta:]*([:of_nat(Suc k):]*t*q+?X*t*pderiv q))=
     [:alpha:]*?X*pderiv(?X*t)*q-
     [:beta:]*([:of_nat(Suc k):]*(?X*t)*q+?X*(?X*t)*pderiv q)"
     by (simp only: pderiv_mult derivative_X; algebra)
   show ?thesis using reduced by (simp only: expand tshape)
 qed
 have reduced2: "[:alpha:]*(t+?X*pderiv t)*q-
   [:beta:]*([:of_nat(Suc k):]*t*q+?X*t*pderiv q)=q"
   by (rule iffD1[OF mult_left_cancel[OF Xnz] factor2])
 have last: "alpha*coeff t 0*coeff q 0-beta*of_nat(Suc k)*coeff t 0*coeff q 0=coeff q 0"
   using arg_cong[where f="\<lambda>p. poly p 0", OF reduced2]
   by (simp add: poly_0_coeff_0 coeff_mult_0 mult.assoc)
 have diag: "alpha=beta*of_nat(Suc k)" using diagonal by (simp only: mk)
 have "coeff q 0=0" using last by (simp only: diag mult.assoc diff_self)
 then show False using qzero by contradiction
qed

section \<open>Positive One Root Factorization\<close>

lemma complex_polynomial_one_root_factorization:
 fixes p::"complex poly"
 assumes nonzero: "p\<noteq>0" and root_bound: "card(set_mset(proots p))\<le>1"
 shows "(\<exists>lam::complex. lam\<noteq>0 \<and> p=[:lam:]) \<or>
   (\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and> p=[:lam:]*[:-alpha,1:]^k)"
proof -
 let ?S="set_mset(proots p)"
 have roots: "?S={z. poly p z=0}" using nonzero by auto
 have leading: "lead_coeff p\<noteq>0" using nonzero by simp
 have decomposition: "p=[:lead_coeff p:]*(\<Prod>z\<in>?S. [:-z,1:]^order z p)"
   using complex_poly_decompose[of p] by (simp add: roots)
 show ?thesis
 proof (cases "?S={}")
   case True
   have shape: "p=[:lead_coeff p:]" using decomposition by (simp only: True prod.empty mult_1_right)
   show ?thesis using leading shape by blast
 next
   case False
   have finiteS: "finite ?S" by simp
   have card_positive: "0<card ?S"
     by (rule iffD2[OF card_gt_0_iff conjI[OF False finiteS]])
   have cardinal: "card ?S=1" using root_bound card_positive by arith
   obtain alpha where singleton: "?S={alpha}" using cardinal by (auto simp: card_Suc_eq)
   have alpha: "poly p alpha=0" using singleton roots by blast
   have positive: "1\<le>order alpha p" using nonzero alpha by (simp add: order_root)
   have shape: "p=[:lead_coeff p:]*[:-alpha,1:]^order alpha p"
     using decomposition
       by (simp only: singleton prod.insert finite.emptyI empty_iff not_False_eq_True prod.empty
           mult_1_right)
   show ?thesis using leading positive shape by blast
 qed
qed

section \<open>Derivative Bracket Roots\<close>

lemma derivative_bracket_root_containment:
 fixes f g::"complex poly" and A B::complex
 assumes g: "g\<noteq>0" and B: "B\<noteq>0"
 and equation: "[:A:]*(pderiv f*g)-[:B:]*(f*pderiv g)=g"
 and root: "poly g z=0"
 shows "poly f z=0"
proof -
 have positive: "0<Polynomial.order z g" using order_gt_0_iff[OF g] root by simp
 obtain k where order: "Polynomial.order z g=Suc k"
   using positive by (cases "Polynomial.order z g") auto
 obtain u where shape: "g=[:-z,1:]^Suc k*u" and not_divides: "\<not>[:-z,1:] dvd u"
   using order_decomp[OF g, of z] unfolding order by blast
 have u: "poly u z\<noteq>0" using not_divides by (simp add: poly_eq_0_iff_dvd)
 let ?X="[:-z,1:]::complex poly"
 have derivative_X: "pderiv ?X=1" by (simp add: pderiv_pCons)
 have scalar: "smult c p=[:c:]*p" for c::complex and p::"complex poly" by simp
 have derivative: "pderiv g=?X^k*([:of_nat(Suc k):]*u+?X*pderiv u)"
   proof -
   have "pderiv g=pderiv(?X^Suc k*u)" by (rule arg_cong[OF shape])
   also have "...=?X^k*([:of_nat(Suc k):]*u+?X*pderiv u)"
   proof -
     have dpower: "pderiv(?X^Suc k)=[:of_nat(Suc k):]*?X^k"
       by (simp only: pderiv_power_Suc derivative_X scalar mult_1_right)
     show ?thesis by (simp only: pderiv_mult dpower; simp only: power_Suc; algebra)
   qed
   finally show ?thesis .
 qed
 have factor: "?X^k*([:A:]*(pderiv f*(?X*u))-
   [:B:]*(f*([:of_nat(Suc k):]*u+?X*pderiv u)))=?X^k*(?X*u)"
 proof -
   have left: "?X^k*([:A:]*(pderiv f*(?X*u))-
     [:B:]*(f*([:of_nat(Suc k):]*u+?X*pderiv u)))=
     [:A:]*(pderiv f*g)-[:B:]*(f*pderiv g)"
     by (subst derivative; subst shape; simp only: power_Suc; algebra)
   have right: "?X^k*(?X*u)=g" by (subst shape; simp only: power_Suc; algebra)
   show ?thesis by (simp only: left right equation)
 qed
 have nonzero: "?X^k\<noteq>0" by simp
 have reduced: "[:A:]*(pderiv f*(?X*u))-
   [:B:]*(f*([:of_nat(Suc k):]*u+?X*pderiv u))=?X*u"
   by (rule iffD1[OF mult_left_cancel[OF nonzero] factor])
 have at_root: "B*poly f z*of_nat(Suc k)*poly u z=0"
   using arg_cong[where f="\<lambda>p. poly p z", OF reduced]
   by (simp add: mult.assoc)
 have knz: "(of_nat(Suc k)::complex)\<noteq>0"
   by (simp only: of_nat_eq_0_iff Suc_not_Zero not_False_eq_True)
 have factors: "B=0 \<or> poly f z=0 \<or> (of_nat(Suc k)::complex)=0 \<or> poly u z=0"
   using at_root by (simp only: mult_eq_0_iff; blast)
 show ?thesis using factors B u knz by blast
qed

lemma derivative_bracket_root_count:
 fixes f g::"complex poly" and A B::complex
 assumes g: "g\<noteq>0" and B: "B\<noteq>0"
 and equation: "[:A:]*(pderiv f*g)-[:B:]*(f*pderiv g)=g"
 shows "card {z. poly g z=0}\<le>degree f"
proof -
 have f: "f\<noteq>0" using equation g by auto
 have subset: "{z. poly g z=0}\<subseteq>{z. poly f z=0}"
   using derivative_bracket_root_containment[OF g B equation] by blast
 have "card {z. poly g z=0}\<le>card {z. poly f z=0}"
   by (rule card_mono[OF poly_roots_finite[OF f] subset])
 also have "...\<le>degree f" by (rule poly_roots_degree[OF f])
 finally show ?thesis .
qed

lemma derivative_bracket_top_degree_balance:
 fixes f g::"complex poly" and A B::complex
 assumes gdegree: "0<degree g" and fdegree: "2\<le>degree f"
 and equation: "[:A:]*(pderiv f*g)-[:B:]*(f*pderiv g)=g"
 shows "A*of_nat(degree f)=B*of_nat(degree g)"
proof -
 let ?L="degree f" let ?e="degree g"
 let ?j="(?L-1)+?e"
 have f: "f\<noteq>0" using fdegree by auto
 have g: "g\<noteq>0" using gdegree by auto
 have topf: "coeff f ?L\<noteq>0" using f by simp
 have topg: "coeff g ?e\<noteq>0" using g by simp
 have indices: "?L+(?e-1)=?j" using fdegree gdegree by arith
 have findex: "Suc(?L-1)=?L" using fdegree by arith
 have gindex: "Suc(?e-1)=?e" using gdegree by arith
 have derivative_f: "coeff(pderiv f)(?L-1)=of_nat ?L*coeff f ?L"
   by (simp only: coeff_pderiv findex)
 have derivative_g: "coeff(pderiv g)(?e-1)=of_nat ?e*coeff g ?e"
   by (simp only: coeff_pderiv gindex)
 have first_product: "coeff(pderiv f*g) ?j=coeff(pderiv f)(?L-1)*coeff g ?e"
   using coeff_mult_degree_sum[of "pderiv f" g] by (simp only: degree_pderiv)
 have second_product: "coeff(f*pderiv g) ?j=coeff f ?L*coeff(pderiv g)(?e-1)"
   using coeff_mult_degree_sum[of f "pderiv g"] by (simp only: degree_pderiv indices)
 have zero: "coeff g ?j=0" using fdegree by (intro coeff_eq_0) arith
 have coefficient: "A*(of_nat ?L*coeff f ?L*coeff g ?e)-
   B*(coeff f ?L*(of_nat ?e*coeff g ?e))=0"
 proof -
   have raw: "A*coeff(pderiv f*g) ?j-B*coeff(f*pderiv g) ?j=coeff g ?j"
     using arg_cong[where f="\<lambda>p. coeff p ?j", OF equation]
     by simp
   show ?thesis using raw
     by (simp only: first_product second_product derivative_f derivative_g zero)
 qed
 have polynomial_identity: "A*(of_nat ?L*coeff f ?L*coeff g ?e)-
   B*(coeff f ?L*(of_nat ?e*coeff g ?e))=
   (A*of_nat ?L-B*of_nat ?e)*(coeff f ?L*coeff g ?e)"
   by algebra
 have cancelled: "A*of_nat ?L-B*of_nat ?e=0"
   using coefficient topf topg by (simp only: polynomial_identity mult_eq_0_iff; blast)
 show ?thesis using cancelled by simp
qed

end
