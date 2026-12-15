theory Scalar_Companion_Classification
  imports "HOL-Computational_Algebra.Polynomial" Sparse_Polynomial_Rigidity "HOL.Complex"
    "HOL-Computational_Algebra.Fundamental_Theorem_Algebra"
begin

text \<open>Semiring polynomial convolution, companion degree/root equations, multiplicity
transport, double-root uniqueness, and scalar classification.\<close>

section \<open>Root Multiplicity Adapter\<close>

definition rootMultiplicity :: "complex \<Rightarrow> complex poly \<Rightarrow> nat" where
  "rootMultiplicity a p = (if p=0 then 0 else Polynomial.order a p)"

lemma rootMultiplicity_zero [simp]: "rootMultiplicity a 0 = 0"
  by (simp add: rootMultiplicity_def)

lemma rootMultiplicity_eq_order:
  "p \<noteq> 0 \<Longrightarrow> rootMultiplicity a p = Polynomial.order a p"
  by (simp add: rootMultiplicity_def)

lemma rootMultiplicity_eq_count_proots:
  "rootMultiplicity a p = count (proots p) a"
  by (cases "p=0") (simp_all add: rootMultiplicity_def)

section \<open>Scalar Recurrence\<close>

fun recSeq :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "recSeq s L 0 = -1"
| "recSeq s L (Suc j) =
    (-(of_nat s * (of_nat L - of_nat j)) * recSeq s L j + (if j=0 then 1 else 0)) /
      (1 + of_nat s * (of_nat j + 1))"

lemma recSeq_succ:
  "recSeq s L (j+1) =
    (-(of_nat s * (of_nat L - of_nat j)) * recSeq s L j + (if j=0 then 1 else 0)) /
      (1 + of_nat s * (of_nat j + 1))"
  by simp

lemma recSeq_sign:
  assumes hs: "1 \<le> s" and hL: "1 \<le> L"
  shows "\<forall>j\<le>L. 0 < (-1 :: real) ^ (j+1) * recSeq s L j"
proof -
  have spos: "0 < s" using hs by arith
  have sr: "(0::real) < of_nat s" using spos by simp
  have sign: "j \<le> L \<longrightarrow> 0 < (-1::real) ^ (j+1) * recSeq s L j" for j
  proof (induction j)
    case 0
    show ?case by simp
  next
    case (Suc j)
    show ?case
    proof
      assume hj: "Suc j \<le> L"
      have jle: "j \<le> L" using hj by arith
      have prev: "0 < (-1::real) ^ (j+1) * recSeq s L j" by (rule mp[OF Suc.IH jle])
      have nonneg: "(0::real) \<le> of_nat s * (of_nat j + 1)"
        by (intro mult_nonneg_nonneg) simp_all
      have den: "(0::real) < 1 + of_nat s * (of_nat j + 1)" using nonneg by linarith
      have jl: "j < L" using hj by arith
      have difference: "(0::real) < of_nat L - of_nat j" using jl by simp
      show "0 < (-1::real) ^ (Suc j+1) * recSeq s L (Suc j)"
      proof (cases "j=0")
        case True
        have nonneg': "(0::real) \<le> of_nat s * of_nat L"
          by (intro mult_nonneg_nonneg) simp_all
        have num: "(0::real) < of_nat s * of_nat L + 1" using nonneg' by linarith
        have den0: "(0::real) < 1 + of_nat s" using den True by simp
        have pos: "(0::real) < (of_nat s * of_nat L + 1) / (1 + of_nat s)"
          by (rule divide_pos_pos[OF num den0])
        show ?thesis using pos True by simp
      next
        case False
        let ?u = "of_nat s * (of_nat L - of_nat j) :: real"
        let ?d = "1 + of_nat s * (of_nat j + 1) :: real"
        have recur: "recSeq s L (Suc j) = -?u * recSeq s L j / ?d"
          using False by simp
        have index: "Suc j + 1 = Suc (j+1)" by simp
        have ident: "(-1::real) ^ (Suc j+1) * (-?u * recSeq s L j / ?d) =
            (?u / ?d) * ((-1::real) ^ (j+1) * recSeq s L j)"
          by (simp only: index power_Suc divide_inverse; algebra)
        have pos: "0 < (?u / ?d) * ((-1::real) ^ (j+1) * recSeq s L j)"
          by (rule mult_pos_pos[OF divide_pos_pos[OF mult_pos_pos[OF sr difference] den] prev])
        show ?thesis using pos by (simp only: recur ident)
      qed
    qed
  qed
  show ?thesis using sign by blast
qed

lemma recSeq_eq_zero:
  assumes hL: "1 \<le> L"
  shows "\<forall>j. L < j \<longrightarrow> recSeq s L j = 0"
proof
  fix j
  show "L < j \<longrightarrow> recSeq s L j = 0"
  proof (induction j)
    case 0
    show ?case by simp
  next
    case (Suc j)
    show ?case
    proof
      assume hj: "L < Suc j"
      have jnz: "j \<noteq> 0" using hL hj by arith
      show "recSeq s L (Suc j) = 0"
      proof (cases "L < j")
        case True
        have rec: "recSeq s L j = 0" by (rule mp[OF Suc.IH True])
        show ?thesis using jnz by (simp add: rec)
      next
        case False
        have "j=L" using hj False by arith
        then show ?thesis using jnz by simp
      qed
    qed
  qed
qed

section \<open>Alternating Square Support\<close>

text \<open>Local finite-convolution adapter; no additional source declaration credit.\<close>
lemma alternating_square_support:
  fixes p :: "complex poly" and y :: "nat \<Rightarrow> real"
  assumes coeffs: "\<And>k. coeff p k = of_real (y k)"
    and sign: "\<And>k. k\<le>e \<Longrightarrow> 0 < (-1)^k * y k"
    and tail: "\<And>k. e<k \<Longrightarrow> y k=0"
  shows "2*e+1 \<le> termCount (p^2)"
proof -
  have nonneg: "0\<le>(-1)^k*y k" for k
  proof (cases "k\<le>e")
    case True show ?thesis by (rule less_imp_le[OF sign[OF True]])
  next
    case False then have "y k=0" by (intro tail) arith
    then show ?thesis by simp
  qed
  have nz: "coeff (p^2) n \<noteq> 0" if hn: "n\<le>2*e" for n
  proof -
    have fac: "(-1::real)^n*(y k*y(n-k)) = ((-1)^k*y k)*((-1)^(n-k)*y(n-k))"
      if "k\<le>n" for k
    proof -
      have pow: "(-1::real)^n = (-1)^k * (-1)^(n-k)"
        using power_add[of "-1::real" k "n-k"] that by simp
      show ?thesis by (simp only: pow; algebra)
    qed
    have left: "min n e\<le>e" by simp
    have right: "n-min n e\<le>e" using hn by arith
    have kn: "min n e\<le>n" by simp
    have positive: "0 < (-1::real)^n*(y(min n e)*y(n-min n e))"
      by (subst fac[OF kn]) (rule mult_pos_pos[OF sign[OF left] sign[OF right]])
    have pos: "0 < (\<Sum>k\<le>n. (-1::real)^n*(y k*y(n-k)))"
    proof (rule sum_pos2[where i="min n e"])
      show "finite {..n}" by simp
      show "min n e \<in> {..n}" by simp
      show "0 < (-1::real)^n*(y(min n e)*y(n-min n e))" by (rule positive)
      fix k assume "k\<in>{..n}"
      then have bound: "k\<le>n" by simp
      show "0\<le>(-1::real)^n*(y k*y(n-k))"
        by (simp only: fac[OF bound]; rule mult_nonneg_nonneg[OF nonneg nonneg])
    qed
    have sum: "coeff (p^2) n = of_real (\<Sum>k\<le>n. y k*y(n-k))"
      by (simp add: power2_eq_square coeff_mult coeffs)
    show ?thesis
    proof
      assume "coeff (p^2) n=0"
      then have "(\<Sum>k\<le>n. y k*y(n-k))=0" by (simp only: sum of_real_eq_0_iff)
      with pos show False by (simp add: sum_distrib_left[symmetric])
    qed
  qed
  have "{..<2*e+1} \<subseteq> sparse_support (p^2)" using nz by auto
  then have "card {..<2*e+1} \<le> card (sparse_support (p^2))"
    by (rule card_mono[OF finite_sparse_support])
  then show ?thesis by (simp add: termCount_def)
qed

section \<open>Semiring Polynomial Product\<close>

text \<open>Isabelle's standard polynomial product has commutative coefficients.
This finite convolution adapter preserves Lean's arbitrary Semiring domain,
including noncommutative and trivial semirings. No multiplicative unit is used.\<close>

definition semiring_poly_mult :: "'a::semiring_0 poly \<Rightarrow> 'a poly \<Rightarrow> 'a poly" where
  "semiring_poly_mult p q = Poly (map
    (\<lambda>k. \<Sum>i\<le>k. coeff p i * coeff q (k-i)) [0..<Suc (degree p + degree q)])"

lemma coeff_semiring_poly_mult:
  "coeff (semiring_poly_mult p q) k = (\<Sum>i\<le>k. coeff p i * coeff q (k-i))"
proof (cases "k \<le> degree p + degree q")
  case True
  then show ?thesis by (simp add: semiring_poly_mult_def nth_default_def del: upt_Suc)
next
  case False
  have vanishes: "(\<Sum>i\<le>k. coeff p i * coeff q (k-i)) = 0"
  proof (rule sum.neutral, clarify)
    fix i assume "i \<le> k"
    show "coeff p i * coeff q (k-i) = 0"
    proof (cases "degree p < i")
      case True then show ?thesis by (simp add: coeff_eq_0)
    next
      case False
      with \<open>\<not> k \<le> degree p + degree q\<close> have "degree q < k-i" by arith
      then show ?thesis by (simp add: coeff_eq_0)
    qed
  qed
  from False show ?thesis by (simp add: semiring_poly_mult_def nth_default_def vanishes)
qed

lemma semiring_poly_mult_eq_mult:
  fixes p q :: "'a::comm_semiring_0 poly"
  shows "semiring_poly_mult p q = p * q"
  by (rule poly_eqI) (simp only: coeff_semiring_poly_mult coeff_mult)

lemma coeff_mul_of_natDegree_le':
  fixes p q :: "'a::semiring_0 poly"
  assumes hp: "degree p \<le> m" and hq: "degree q \<le> n"
  shows "coeff (semiring_poly_mult p q) (m+n) = coeff p m * coeff q n"
proof -
  have summand: "coeff p i * coeff q (m+n-i) =
      (if i=m then coeff p m * coeff q n else 0)" for i
  proof (cases "i=m")
    case True then show ?thesis by simp
  next
    case False
    note ine = False
    show ?thesis
    proof (cases "i < m")
      case True
      with hq have "degree q < m+n-i" by arith
      then show ?thesis using ine by (simp add: coeff_eq_0)
    next
      case False
      with hp ine have "degree p < i" by arith
      then show ?thesis using ine by (simp add: coeff_eq_0)
    qed
  qed
  show ?thesis by (simp add: coeff_semiring_poly_mult summand)
qed

lemma coeff_mult_of_degree_le:
  fixes p q :: "'a::comm_semiring_0 poly"
  assumes "degree p \<le> m" "degree q \<le> n"
  shows "coeff (p*q) (m+n) = coeff p m * coeff q n"
  using coeff_mul_of_natDegree_le'[OF assms]
  by (simp only: semiring_poly_mult_eq_mult)

section \<open>Companion Degree\<close>

definition CompanionEq :: "int \<Rightarrow> int \<Rightarrow> complex poly \<Rightarrow> complex poly \<Rightarrow> bool" where
  "CompanionEq rho s r f \<longleftrightarrow>
    [:of_int rho - of_int s:] * [:0,1:] * f * pderiv r -
      (f + [:of_int rho:] * [:0,1:] * pderiv f + 1) * r = 0"

definition Comp :: "nat \<Rightarrow> nat \<Rightarrow> complex poly \<Rightarrow> complex poly \<Rightarrow> bool" where
  "Comp rho s r f \<longleftrightarrow>
    [:of_nat rho - of_nat s:] * [:0,1:] * f * pderiv r =
      (f + [:of_nat rho:] * [:0,1:] * pderiv f + 1) * r"

lemma companionEq_natCast_iff:
  "CompanionEq (int rho) (int s) r f \<longleftrightarrow> Comp rho s r f"
  by (simp add: CompanionEq_def Comp_def)

lemma natDegree_euler_le:
  fixes p :: "complex poly"
  shows "degree (euler p) \<le> degree p"
  by (rule degree_le) (simp add: coeff_euler coeff_eq_0)

lemma Comp_euler_form:
  assumes h: "Comp rho s r f"
  shows "[:of_nat rho - of_nat s:] * (f * euler r) =
    (f + [:of_nat rho:] * euler f + 1) * r"
  using h by (simp add: Comp_def euler_def monom_altdef mult_ac)

lemma Comp_f_eval_zero:
  assumes h: "Comp rho s r f" and hr0: "poly r 0 = 1"
  shows "poly f 0 = -1"
proof -
  have h0: "poly ([:of_nat rho - of_nat s:] * [:0,1:] * f * pderiv r) 0 =
    poly ((f + [:of_nat rho:] * [:0,1:] * pderiv f + 1) * r) 0"
    using h unfolding Comp_def by simp
  with hr0 show ?thesis by (simp add: eq_neg_iff_add_eq_0)
qed

lemma Comp_natDegree_f_pos:
  assumes h: "Comp rho s r f" and hs: "s < rho"
    and hr0: "poly r 0 = 1" and hr: "0 < degree r"
  shows "0 < degree f"
proof (rule ccontr)
  assume "\<not> 0 < degree f"
  then have hf0: "degree f = 0" by simp
  obtain c where fc: "f = [:c:]" using degree_eq_zeroE[OF hf0] by blast
  have f: "f = [:-1:]" using Comp_f_eval_zero[OF h hr0] fc by simp
  have delta: "(of_nat rho - of_nat s :: complex) \<noteq> 0" using hs by simp
  have "pderiv r = 0" using h delta by (simp add: Comp_def f one_pCons)
  then show False using hr by (simp add: pderiv_eq_0_iff)
qed

lemma Comp_degree_identity:
  assumes h: "Comp rho s r f" and hs: "s < rho"
    and hr: "0 < degree r" and hf: "0 < degree f"
  shows "(rho-s) * degree r = 1 + rho * degree f"
proof -
  let ?L = "degree f"
  let ?e = "degree r"
  have fnz: "f \<noteq> 0" using hf by auto
  have rnz: "r \<noteq> 0" using hr by auto
  have lead: "coeff f ?L * coeff r ?e \<noteq> 0" using fnz rnz by simp
  have bound: "degree (f + [:of_nat rho:] * euler f + 1) \<le> ?L"
    by (intro degree_add_le) (auto intro: order_trans[OF degree_smult_le] natDegree_euler_le)
  have hc: "coeff ([:of_nat rho - of_nat s:] * (f * euler r)) (?L+?e) =
      coeff ((f + [:of_nat rho:] * euler f + 1) * r) (?L+?e)"
    using Comp_euler_form[OF h] by simp
  have rhs: "coeff ((f + [:of_nat rho:] * euler f + 1) * r) (?L+?e) =
      coeff (f + [:of_nat rho:] * euler f + 1) ?L * coeff r ?e"
    by (rule coeff_mult_of_degree_le[OF bound order_refl])
  have equation: "(of_nat rho - of_nat s) * (coeff f ?L * (of_nat ?e * coeff r ?e)) =
    (coeff f ?L + of_nat rho * (of_nat ?L * coeff f ?L)) * coeff r ?e"
    using hc hf unfolding rhs
    by (simp add: coeff_mult_of_degree_le[OF order_refl natDegree_euler_le] coeff_euler)
  have algebra: "(a * (b * (c*d)) - (b + e*(f*b))*d) =
      (a*c-(1+e*f))*(b*d)" for a b c d e f :: complex
    by (simp add: algebra_simps)
  have product_zero: "((of_nat rho - of_nat s) * of_nat ?e -
      (1 + of_nat rho * of_nat ?L)) * (coeff f ?L * coeff r ?e) = 0"
    using equation by (simp only: algebra[symmetric] diff_self)
  have cast_eq: "(of_nat rho - of_nat s :: complex) * of_nat ?e =
      1 + of_nat rho * of_nat ?L"
    using product_zero lead by auto
  have "(of_nat ((rho-s)*?e) :: complex) = of_nat (1+rho*?L)"
    unfolding of_nat_mult of_nat_add of_nat_1 of_nat_diff[OF less_imp_le[OF hs]]
    by (rule cast_eq)
  then show ?thesis by (simp only: of_nat_eq_iff)
qed

lemma Comp_natDegree_f_lt:
  assumes h: "Comp rho s r f" and hs: "s < rho"
    and hr: "0 < degree r" and hf: "0 < degree f"
  shows "degree f < degree r"
proof (rule ccontr)
  assume "\<not> degree f < degree r"
  then have le: "degree r \<le> degree f" by simp
  have a: "(rho-s) * degree r \<le> (rho-s) * degree f"
    by (rule mult_le_mono2[OF le])
  have b: "(rho-s) * degree f \<le> rho * degree f"
    by (rule mult_le_mono1) simp
  have eq: "(rho-s) * degree r = 1+rho*degree f"
    by (rule Comp_degree_identity[OF h hs hr hf])
  from a b eq show False by arith
qed

section \<open>Companion Roots\<close>

lemma Comp_root_slope:
  assumes h: "Comp rho s r f" and hs: "s < rho"
    and hr0: "poly r 0 = 1" and ha: "poly r a = 0"
  shows "poly f a = 0 \<and>
    a * poly (pderiv f) a * ((of_nat rho-of_nat s) * of_nat (rootMultiplicity a r)-of_nat rho) = 1"
proof -
  have rnz: "r \<noteq> 0" using hr0 by auto
  have anz: "a \<noteq> 0" using hr0 ha by auto
  have dnz: "(of_nat rho-of_nat s :: complex) \<noteq> 0" using hs by simp
  have jpos: "0 < Polynomial.order a r" using ha order_gt_0_iff[OF rnz] by simp
  obtain k where jk: "Polynomial.order a r = Suc k"
    using jpos by (cases "Polynomial.order a r") auto
  obtain u where ru: "r = [:-a,1:] ^ Suc k * u" and und: "\<not> [:-a,1:] dvd u"
    using order_decomp[OF rnz, of a] unfolding jk by blast
  have unz: "poly u a \<noteq> 0" using und by (simp add: poly_eq_0_iff_dvd)
  let ?B = "[:-a,1:]"
  have bnz: "?B \<noteq> 0" by simp
  have bknz: "?B^k \<noteq> 0" using bnz by simp
  let ?D = "[:of_nat (Suc k):] * u + ?B * pderiv u"
  let ?A = "[:of_nat rho-of_nat s:]"
  let ?R = "[:of_nat rho:]"
  let ?X = "[:0,1:] :: complex poly"
  have dr: "pderiv r = ?B ^ k * ?D"
    unfolding ru pderiv_mult pderiv_power_Suc
    by (simp add: pderiv_pCons algebra_simps smult_add_right smult_diff_right)
  have e1: "?B^k * (?A * ?X * f * ?D) =
      ?B^k * ((f + ?R * ?X * pderiv f + 1) * ?B * u)"
    using h unfolding Comp_def dr
    by (simp only: ru power_Suc mult_ac)
  have h1: "?A * ?X * f * ?D = (f + ?R * ?X * pderiv f + 1) * ?B * u"
    using e1 by (simp only: mult_left_cancel[OF bknz])
  have ev1: "(of_nat rho-of_nat s) * a * poly f a * (of_nat (Suc k) * poly u a) = 0"
    using arg_cong[OF h1, of "\<lambda>p. poly p a"] by (simp add: mult_ac)
  have knz: "(of_nat (Suc k)::complex) \<noteq> 0" by (rule of_nat_neq_0)
  have fa: "poly f a = 0" using ev1 dnz anz unz knz by auto
  obtain g where fg: "f = ?B * g"
    using fa unfolding poly_eq_0_iff_dvd dvd_def by blast
  have df: "pderiv f = g + ?B * pderiv g"
    unfolding fg pderiv_mult by (simp add: pderiv_pCons)
  have e2: "?B * (?A * ?X * g * ?D) =
      ?B * ((?B*g + ?R * ?X * (g + ?B*pderiv g) + 1) * u)"
    using h1 unfolding df by (simp only: fg mult_ac)
  have h2: "?A * ?X * g * ?D = (?B*g + ?R * ?X * (g + ?B*pderiv g) + 1) * u"
    using e2 by (simp only: mult_left_cancel[OF bnz])
  have ev2: "(of_nat rho-of_nat s) * a * poly g a * (of_nat (Suc k)*poly u a) =
      (of_nat rho*a*poly g a+1)*poly u a"
    using arg_cong[OF h2, of "\<lambda>p. poly p a"] by (simp add: mult_ac)
  have alg: "(d*a*b*(j*u) - (v*a*b+1)*u) = (a*b*(d*j-v)-1)*u"
    for d a b j u v :: complex by (simp add: algebra_simps)
  have z: "(a * poly g a * ((of_nat rho-of_nat s)*of_nat (Suc k)-of_nat rho)-1)*poly u a=0"
    using ev2 by (simp only: alg[symmetric] diff_self)
  have slope: "a * poly g a * ((of_nat rho-of_nat s)*of_nat (Suc k)-of_nat rho)=1"
    using z unz by auto
  show ?thesis using fa slope rnz by (simp add: df rootMultiplicity_eq_order jk)
qed

lemma Comp_slope_of_not_root:
  assumes h: "Comp rho s r f" and hf: "poly f gamma = 0" and hr: "poly r gamma \<noteq> 0"
  shows "of_nat rho * gamma * poly (pderiv f) gamma = -1"
proof -
  have e: "poly ([:of_nat rho-of_nat s:] * [:0,1:] * f * pderiv r) gamma =
    poly ((f + [:of_nat rho:] * [:0,1:] * pderiv f + 1) * r) gamma"
    using h unfolding Comp_def by simp
  have "of_nat rho * gamma * poly (pderiv f) gamma + 1 = 0"
    using e hf hr by (auto simp: mult_ac)
  then show ?thesis by (simp add: eq_neg_iff_add_eq_0)
qed

lemma Comp_isRoot_f:
  assumes "Comp rho s r f" "s<rho" "poly r 0=1" "poly r a=0"
  shows "poly f a=0"
  using Comp_root_slope[OF assms] by blast

lemma Comp_unique:
  assumes h1: "Comp rho s r f1" and h2: "Comp rho s r f2" and hr0: "poly r 0=1"
  shows "f1=f2"
proof (rule ccontr)
  assume "f1 \<noteq> f2"
  then have dnz: "f1-f2 \<noteq> 0" by simp
  obtain q where dq: "f1-f2 = [:0,1:] ^ Polynomial.order 0 (f1-f2) * q"
    and qnd: "\<not> [:0,1:] dvd q" using order_decomp[OF dnz, of 0] by simp blast
  have qnz: "poly q 0 \<noteq> 0" using qnd by (simp add: dvd_iff_poly_eq_0)
  let ?A = "[:of_nat rho-of_nat s:]"
  let ?R = "[:of_nat rho:]"
  let ?X = "[:0,1:] :: complex poly"
  have subeq: "?A*?X*f1*pderiv r - ?A*?X*f2*pderiv r =
    (f1+?R*?X*pderiv f1+1)*r - (f2+?R*?X*pderiv f2+1)*r"
    using h1 h2 unfolding Comp_def by simp
  have deq: "?A*?X*(f1-f2)*pderiv r = ((f1-f2)+?R*?X*pderiv(f1-f2))*r"
    using subeq
      by (simp only: pderiv_diff algebra_simps mult_1_left add_left_cancel add_right_cancel)
  show False
  proof (cases "Polynomial.order 0 (f1-f2)")
    case 0
    have "f1-f2=q" using dq 0 by simp
    then have key0: "?A*?X*q*pderiv r = (q+?R*?X*pderiv q)*r" using deq by simp
    have "poly q 0 = 0" using arg_cong[OF key0, of "\<lambda>p. poly p 0"] hr0 by simp
    then show False using qnz by contradiction
  next
    case (Suc k)
    have d: "f1-f2=?X^Suc k*q" using dq Suc by simp
    have der: "pderiv (?X^Suc k*q) = ?X^k * ([:of_nat (Suc k):]*q+?X*pderiv q)"
      unfolding pderiv_mult pderiv_power_Suc
      by (simp add: pderiv_pCons algebra_simps smult_add_right smult_diff_right)
    have e: "?X^Suc k * (?A*?X*q*pderiv r) =
      ?X^Suc k * ((q+?R*([:of_nat (Suc k):]*q+?X*pderiv q))*r)"
      using deq unfolding d der
        by (simp add: power_Suc algebra_simps smult_add_right smult_diff_right)
    have xnz: "?X^Suc k \<noteq> 0" by simp
    have key: "?A*?X*q*pderiv r = (q+?R*([:of_nat (Suc k):]*q+?X*pderiv q))*r"
      using e by (simp only: mult_left_cancel[OF xnz])
    have ev: "poly q 0 + of_nat rho*(of_nat (Suc k)*poly q 0)=0"
      using arg_cong[OF key, of "\<lambda>p. poly p 0"] hr0 by simp
    have alg: "q + v*(j*q) = (1+v*j)*q" for q v j :: complex
      by (simp add: algebra_simps)
    have cast: "(1+of_nat rho*of_nat (Suc k) :: complex) = of_nat (1+rho*Suc k)"
      by (simp add: algebra_simps)
    have cnz: "(1+of_nat rho*of_nat (Suc k) :: complex) \<noteq> 0"
      by (simp only: cast of_nat_eq_0_iff)
    show False using ev qnz cnz by (simp only: alg mult_eq_0_iff; blast)
  qed
qed

lemma Comp_comp_C_mul_X:
  assumes h: "Comp rho s r f"
  shows "Comp rho s (pcompose r [:0,c:]) (pcompose f [:0,c:])"
proof -
  have e: "poly ([:of_nat rho-of_nat s:]*[:0,1:]*f*pderiv r) (c*z) =
    poly ((f+[:of_nat rho:]*[:0,1:]*pderiv f+1)*r) (c*z)" for z
    using h unfolding Comp_def by simp
  have pointwise: "poly ([:of_nat rho-of_nat s:]*[:0,1:]*pcompose f [:0,c:]*pderiv (pcompose r [:0,c:])) z =
    poly ((pcompose f [:0,c:]+[:of_nat rho:]*[:0,1:]*pderiv (pcompose f [:0,c:])+1)*pcompose r [:0,c:]) z" for z
    using e[of z] by (simp add: pderiv_pcompose pderiv_pCons poly_pcompose mult_ac)
  show ?thesis unfolding Comp_def
    by (rule poly_eq_poly_eq_iff[THEN iffD1]) (rule ext, rule pointwise)
qed

lemma companion_cnj_deriv:
  "pderiv (map_poly cnj p) = map_poly cnj (pderiv p)"
  by (rule poly_eqI) (simp add: coeff_pderiv coeff_map_poly)

lemma Comp_map_conj:
  assumes h: "Comp rho s r f"
  shows "Comp rho s (map_poly cnj r) (map_poly cnj f)"
proof -
  have e: "cnj (poly ([:of_nat rho-of_nat s:]*[:0,1:]*f*pderiv r) (cnj z)) =
    cnj (poly ((f+[:of_nat rho:]*[:0,1:]*pderiv f+1)*r) (cnj z))" for z
    using h unfolding Comp_def by simp
  have pointwise: "poly ([:of_nat rho-of_nat s:]*[:0,1:]*map_poly cnj f*pderiv (map_poly cnj r)) z =
    poly ((map_poly cnj f+[:of_nat rho:]*[:0,1:]*pderiv (map_poly cnj f)+1)*map_poly cnj r) z" for z
    using e[of z] by (simp add: companion_cnj_deriv)
  show ?thesis unfolding Comp_def
    by (rule poly_eq_poly_eq_iff[THEN iffD1]) (rule ext, rule pointwise)
qed

lemma Comp_sq_support_rigid:
  assumes h: "Comp rho s r f" and hs: "s<rho" and hr0: "poly r 0=1" and hr: "0<degree r"
  shows "\<forall>zeta::complex. (\<forall>n\<in>sparse_support (r^2). zeta^n=1) \<longrightarrow> zeta=1"
proof (intro allI impI)
  fix zeta :: complex
  assume hz: "\<forall>n\<in>sparse_support (r^2). zeta^n=1"
  have rnz: "r \<noteq> 0" using hr by auto
  have hf: "0<degree f" by (rule Comp_natDegree_f_pos[OF h hs hr0 hr])
  have fnz: "f \<noteq> 0" using hf by auto
  have power_comp: "pcompose (p^n) [:0,zeta:] = pcompose p [:0,zeta:] ^ n"
    for p :: "complex poly" and n by (induction n) (simp_all add: pcompose_mult pcompose_1)
  have sq: "pcompose r [:0,zeta:] ^ 2 = r^2"
  proof (unfold power_comp[symmetric], rule poly_eqI)
    fix n
    show "coeff (pcompose (r^2) [:0,zeta:]) n = coeff (r^2) n"
      using hz by (cases "coeff (r^2) n=0") (auto simp: coeff_comp_C_mul_X)
  qed
  have alg: "(a-b)*(a+b)=a^2-b^2" for a b :: "complex poly"
    by (simp add: power2_eq_square algebra_simps)
  have prod: "(pcompose r [:0,zeta:]-r)*(pcompose r [:0,zeta:]+r)=0"
    by (simp only: alg sq diff_self)
  have rscale: "pcompose r [:0,zeta:]=r"
  proof (cases "pcompose r [:0,zeta:]-r=0")
    case True
    then show ?thesis by simp
  next
    case False
    with prod have sum: "pcompose r [:0,zeta:]+r=0" by auto
    have "(2::complex)=0" using arg_cong[OF sum, of "\<lambda>p. poly p 0"] hr0
      by (simp add: eval_zero_comp_C_mul_X)
    then show ?thesis by simp
  qed
  have fscale: "pcompose f [:0,zeta:]=f"
    by (rule Comp_unique[OF _ h hr0]) (use Comp_comp_C_mul_X[OF h, of zeta] rscale in simp)
  have re: "zeta ^ degree r = 1"
    using arg_cong[OF rscale, of "\<lambda>p. coeff p (degree r)"] rnz
    by (simp add: coeff_comp_C_mul_X)
  have fe: "zeta ^ degree f = 1"
    using arg_cong[OF fscale, of "\<lambda>p. coeff p (degree f)"] fnz
    by (simp add: coeff_comp_C_mul_X)
  have di: "(rho-s)*degree r=1+rho*degree f" by (rule Comp_degree_identity[OF h hs hr hf])
  have "zeta = zeta^(1+rho*degree f)"
    by (simp only: power_add mult.commute[of rho "degree f"] power_mult fe power_one power_one_right
        mult_1_right)
  also have "\<dots> = zeta^((rho-s)*degree r)" by (simp only: di)
  also have "\<dots> = 1" by (simp only: mult.commute[of "rho-s" "degree r"] power_mult re power_one)
  finally show "zeta=1" .
qed

section \<open>Weighted Face Rigidity\<close>

lemma weightedFaceEuler_eq_constant_forces_degree_zero:
  fixes A B::"complex poly" and d ell c::nat
  assumes A: "A\<noteq>0" and B: "B\<noteq>0"
    and equation: "A*B+[:of_nat d:]*A*euler B+[:of_nat ell:]*euler A*B=[:of_nat c:]"
  shows "degree A=0 \<and> degree B=0"
proof (rule ccontr)
  assume notzero: "\<not>(degree A=0 \<and> degree B=0)"
  let ?m = "degree A" let ?n = "degree B"
  have positive: "0<?m+?n" using notzero by arith
  have at: "coeff A ?m\<noteq>0" and bt: "coeff B ?n\<noteq>0"
    using A B by simp_all
  have ab: "coeff (A*B) (?m+?n)=coeff A ?m*coeff B ?n"
    by (rule coeff_mult_degree_sum)
  have ae_top: "coeff (A*euler B) (?m+?n)=coeff A ?m*(of_nat ?n*coeff B ?n)"
    by (simp only: coeff_mult_of_degree_le[OF order_refl natDegree_euler_le] coeff_euler)
  have ae: "coeff ([:of_nat d:]*A*euler B) (?m+?n)= of_nat d*coeff A ?m*(of_nat ?n*coeff B ?n)"
    by (simp only: mult.assoc) (simp add: ae_top mult.assoc)
  have ea_top: "coeff (euler A*B) (?m+?n)=(of_nat ?m*coeff A ?m)*coeff B ?n"
    by (simp only: coeff_mult_of_degree_le[OF natDegree_euler_le order_refl] coeff_euler)
  have ea: "coeff ([:of_nat ell:]*euler A*B) (?m+?n)= of_nat ell*(of_nat ?m*coeff A ?m)*coeff B ?n"
    by (simp only: mult.assoc) (simp add: ea_top mult.assoc)
  have coefficient_equation: "coeff (A*B+[:of_nat d:]*A*euler B+[:of_nat ell:]*euler A*B) (?m+?n)=
    coeff [:of_nat c:] (?m+?n)"
    by (rule arg_cong[OF equation])
  have constant_coefficient: "coeff ([:of_nat c:]::complex poly) (?m+?n)=0"
    using positive by (cases "?m+?n") auto
  have raw: "coeff A ?m*coeff B ?n+of_nat d*coeff (A*euler B) (?m+?n)+
    of_nat ell*coeff (euler A*B) (?m+?n)=0"
    using coefficient_equation by (simp add: ab constant_coefficient mult.assoc)
  have coefficient: "coeff A ?m*coeff B ?n+ of_nat d*coeff A ?m*(of_nat ?n*coeff B ?n)+
    of_nat ell*(of_nat ?m*coeff A ?m)*coeff B ?n=0"
    using raw by (simp only: ae_top ea_top mult.assoc)
  have top: "((1::complex)+ of_nat d* of_nat ?n+ of_nat ell* of_nat ?m)*coeff A ?m*coeff B ?n=0"
    using coefficient by (simp add: algebra_simps)
  have scalar: "((1::complex)+ of_nat d* of_nat ?n+ of_nat ell* of_nat ?m)\<noteq>0"
  proof -
    have cast: "((1::complex)+of_nat d*of_nat ?n+of_nat ell*of_nat ?m)=
      of_nat (1+d*?n+ell*?m)"
      by (simp only: of_nat_add of_nat_mult of_nat_1)
    have natural_nonzero: "1+d*?n+ell*?m\<noteq>0" by arith
    show ?thesis using natural_nonzero by (simp only: cast of_nat_eq_0_iff; auto)
  qed
  show False using top scalar at bt by auto
qed

section \<open>General Companion\<close>

definition GenComp::"nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex poly \<Rightarrow> complex poly \<Rightarrow> bool" where
 "GenComp delta H W r f \<longleftrightarrow> [:of_nat delta:]*[:0,1:]*f*pderiv r=
   ([:of_nat H:]*f+[:of_nat W:]*[:0,1:]*pderiv f+1)*r"

lemma GenComp_constant_relation:
 assumes h: "GenComp delta H W r f" and r0: "poly r 0=1"
 shows "of_nat H*poly f 0+1=0"
proof -
 have eq: "poly ([:of_nat delta:]*[:0,1:]*f*pderiv r) 0=
   poly (([:of_nat H:]*f+[:of_nat W:]*[:0,1:]*pderiv f+1)*r) 0"
   using h unfolding GenComp_def by simp
 show ?thesis using eq r0 by simp
qed

lemma GenComp_euler_form:
 assumes h: "GenComp delta H W r f"
 shows "[:of_nat delta:]*(f*euler r)=([:of_nat H:]*f+[:of_nat W:]*euler f+1)*r"
 using h by (simp add: GenComp_def euler_def monom_altdef mult_ac)

lemma GenComp_natDegree_f_pos:
 assumes h: "GenComp delta H W r f" and delta: "0<delta"
 and r0: "poly r 0=1" and r: "0<degree r"
 shows "0<degree f"
proof (rule ccontr)
 assume "\<not>0<degree f"
 then have f0: "degree f=0" by simp
 obtain c where fc: "f=[:c:]" using degree_eq_zeroE[OF f0] by blast
 have rel: "of_nat H*c+1=0" using GenComp_constant_relation[OF h r0] by (simp add: fc)
 have cnz: "c\<noteq>0" using rel by auto
 have dnz: "(of_nat delta::complex)\<noteq>0" using delta by simp
 have sumzero: "[:of_nat H:]*[:c:]+[:of_nat W:]*[:0,1:]*0+1=(0::complex poly)"
   using rel by (simp add: one_pCons mult.commute)
 have rel_reverse: "c*of_nat H+1=0" using rel by (simp only: mult.commute)
 have reduced: "pCons 0 (smult (c*of_nat delta) (pderiv r))=0"
   using h by (simp add: GenComp_def fc one_pCons rel_reverse)
 have scalar_nonzero: "c*of_nat delta\<noteq>0" using cnz dnz by simp
 have derivative: "pderiv r=0" using reduced scalar_nonzero by simp
 show False using derivative r by (simp add: pderiv_eq_0_iff)
qed

lemma GenComp_degree_identity:
  assumes h: "GenComp delta H W r f"
    and hr: "0 < degree r" and hf: "0 < degree f"
  shows "delta * degree r = H + W * degree f"
proof -
  let ?L = "degree f"
  let ?e = "degree r"
  have fnz: "f \<noteq> 0" using hf by auto
  have rnz: "r \<noteq> 0" using hr by auto
  have lead: "coeff f ?L * coeff r ?e \<noteq> 0" using fnz rnz by simp
  have bound: "degree ([:of_nat H:]*f + [:of_nat W:] * euler f + 1) \<le> ?L"
    by (intro degree_add_le) (auto intro: order_trans[OF degree_smult_le] natDegree_euler_le)
  have hc: "coeff ([:of_nat delta:] * (f * euler r)) (?L+?e) =
      coeff (([:of_nat H:]*f + [:of_nat W:] * euler f + 1) * r) (?L+?e)"
    using GenComp_euler_form[OF h] by simp
  have rhs: "coeff (([:of_nat H:]*f + [:of_nat W:] * euler f + 1) * r) (?L+?e) =
      coeff ([:of_nat H:]*f + [:of_nat W:] * euler f + 1) ?L * coeff r ?e"
    by (rule coeff_mult_of_degree_le[OF bound order_refl])
  have equation: "of_nat delta * (coeff f ?L * (of_nat ?e * coeff r ?e)) =
    (of_nat H*coeff f ?L + of_nat W * (of_nat ?L * coeff f ?L)) * coeff r ?e"
    using hc hf unfolding rhs
    by (simp add: coeff_mult_of_degree_le[OF order_refl natDegree_euler_le] coeff_euler)
  have algebra: "(a * (b * (c*d)) - (v*b + e*(f*b))*d) =
      (a*c-(v+e*f))*(b*d)" for a b c d e f v :: complex
    by (simp add: algebra_simps)
  have product_zero: "(of_nat delta * of_nat ?e -
      (of_nat H + of_nat W * of_nat ?L)) * (coeff f ?L * coeff r ?e) = 0"
    using equation by (simp only: algebra[symmetric] diff_self)
  have cast_eq: "(of_nat delta :: complex) * of_nat ?e =
      of_nat H + of_nat W * of_nat ?L"
    using product_zero lead by auto
  have "(of_nat (delta*?e) :: complex) = of_nat (H+W*?L)"
    unfolding of_nat_mult of_nat_add
    by (rule cast_eq)
  then show ?thesis by (simp only: of_nat_eq_iff)
qed

lemma GenComp_natDegree_f_lt:
 assumes h: "GenComp delta H W r f" and H: "0<H" and bound: "delta\<le>W"
 and r: "0<degree r" and f: "0<degree f"
 shows "degree f<degree r"
proof (rule ccontr)
 assume "\<not>degree f<degree r"
 then have le: "degree r\<le>degree f" by simp
 have lo: "delta*degree r\<le>delta*degree f" by (rule mult_le_mono2[OF le])
 have hi: "delta*degree f\<le>W*degree f" by (rule mult_le_mono1[OF bound])
 have eq: "delta*degree r=H+W*degree f" by (rule GenComp_degree_identity[OF h r f])
 show False using lo hi eq H by arith
qed

lemma GenComp_root_slope:
  assumes h: "GenComp delta H W r f" and delta: "0<delta"
    and hr0: "poly r 0 = 1" and ha: "poly r a = 0"
  shows "poly f a = 0 \<and>
    a * poly (pderiv f) a * ((of_nat delta) * of_nat (rootMultiplicity a r)-of_nat W) = 1"
proof -
  have rnz: "r \<noteq> 0" using hr0 by auto
  have anz: "a \<noteq> 0" using hr0 ha by auto
  have dnz: "(of_nat delta :: complex) \<noteq> 0" using delta by simp
  have jpos: "0 < Polynomial.order a r" using ha order_gt_0_iff[OF rnz] by simp
  obtain k where jk: "Polynomial.order a r = Suc k"
    using jpos by (cases "Polynomial.order a r") auto
  obtain u where ru: "r = [:-a,1:] ^ Suc k * u" and und: "\<not> [:-a,1:] dvd u"
    using order_decomp[OF rnz, of a] unfolding jk by blast
  have unz: "poly u a \<noteq> 0" using und by (simp add: poly_eq_0_iff_dvd)
  let ?B = "[:-a,1:]"
  have bnz: "?B \<noteq> 0" by simp
  have bknz: "?B^k \<noteq> 0" using bnz by simp
  let ?D = "[:of_nat (Suc k):] * u + ?B * pderiv u"
  let ?A = "[:of_nat delta:]"
  let ?R = "[:of_nat W:]"
  let ?C = "[:of_nat H:]"
  let ?X = "[:0,1:] :: complex poly"
  have dr: "pderiv r = ?B ^ k * ?D"
    unfolding ru pderiv_mult pderiv_power_Suc
    by (simp add: pderiv_pCons algebra_simps smult_add_right smult_diff_right)
  have e1: "?B^k * (?A * ?X * f * ?D) =
      ?B^k * ((?C*f + ?R * ?X * pderiv f + 1) * ?B * u)"
    using h unfolding GenComp_def dr
    by (simp only: ru power_Suc mult_ac)
  have h1: "?A * ?X * f * ?D = (?C*f + ?R * ?X * pderiv f + 1) * ?B * u"
    using e1 by (simp only: mult_left_cancel[OF bknz])
  have ev1: "(of_nat delta) * a * poly f a * (of_nat (Suc k) * poly u a) = 0"
    using arg_cong[OF h1, of "\<lambda>p. poly p a"] by (simp add: mult_ac)
  have knz: "(of_nat (Suc k)::complex) \<noteq> 0" by (rule of_nat_neq_0)
  have fa: "poly f a = 0" using ev1 dnz anz unz knz by auto
  obtain g where fg: "f = ?B * g"
    using fa unfolding poly_eq_0_iff_dvd dvd_def by blast
  have df: "pderiv f = g + ?B * pderiv g"
    unfolding fg pderiv_mult by (simp add: pderiv_pCons)
  have e2: "?B * (?A * ?X * g * ?D) =
      ?B * ((?C*(?B*g) + ?R * ?X * (g + ?B*pderiv g) + 1) * u)"
    using h1 unfolding df by (simp only: fg mult_ac)
  have h2: "?A * ?X * g * ?D = (?C*(?B*g) + ?R * ?X * (g + ?B*pderiv g) + 1) * u"
    using e2 by (simp only: mult_left_cancel[OF bnz])
  have ev2: "(of_nat delta) * a * poly g a * (of_nat (Suc k)*poly u a) =
      (of_nat W*a*poly g a+1)*poly u a"
    using arg_cong[OF h2, of "\<lambda>p. poly p a"] by (simp add: mult_ac)
  have alg: "(d*a*b*(j*u) - (v*a*b+1)*u) = (a*b*(d*j-v)-1)*u"
    for d a b j u v :: complex by (simp add: algebra_simps)
  have z: "(a * poly g a * ((of_nat delta)*of_nat (Suc k)-of_nat W)-1)*poly u a=0"
    using ev2 by (simp only: alg[symmetric] diff_self)
  have slope: "a * poly g a * ((of_nat delta)*of_nat (Suc k)-of_nat W)=1"
    using z unz by auto
  show ?thesis using fa slope rnz by (simp add: df rootMultiplicity_eq_order jk)
qed

lemma GenComp_isRoot_f:
 assumes "GenComp delta H W r f" "0<delta" "poly r 0=1" "poly r a=0"
 shows "poly f a=0"
 using GenComp_root_slope[OF assms] by blast

section \<open>Crossing Expand Multiplicity\<close>

lemma native_expand_power:
 "pcompose (p^k) q=(pcompose p q)^k" for p q::"complex poly"
 by (induction k) (simp_all add: pcompose_mult pcompose_1)

lemma native_rootMultiplicity_mult:
 assumes "p*q\<noteq>0"
 shows "rootMultiplicity a (p*q)=rootMultiplicity a p+rootMultiplicity a q"
 using assms by (simp add: rootMultiplicity_eq_order order_mult)

lemma native_rootMultiplicity_power:
 "rootMultiplicity a (p^k)=k*rootMultiplicity a p"
 by (simp add: rootMultiplicity_eq_count_proots proots_power)

lemma X_pow_sub_C_rootMultiplicity_one_at_nonzero:
 fixes rho::nat and c::complex
 assumes rho: "0<rho" and c: "c\<noteq>0"
 shows "rootMultiplicity c ([:0,1:]^rho-[:c^rho:])=1"
proof -
 let ?p="[:0,1:]^rho-[:c^rho:]"
 have degree: "degree (?p::complex poly)=rho"
   using degree_add_eq_left[where p="[:0,1:]^rho::complex poly" and q="-[:c^rho:]"] rho
   by (simp add: degree_power_eq diff_conv_add_uminus)
 have pnz: "?p\<noteq>0" using degree rho by auto
 have root: "poly ?p c=0" by simp
 have derivative: "poly (pderiv ?p) c=of_nat rho*c^(rho-1)"
   by (simp add: pderiv_diff pderiv_power pderiv_pCons)
 have dnz: "poly (pderiv ?p) c\<noteq>0" using rho c by (simp add: derivative)
 have dpnz: "pderiv ?p\<noteq>0" using dnz by auto
 have orderzero: "order c (pderiv ?p)=0" by (simp add: order_eq_0_iff[OF dpnz] dnz)
 have order: "order c ?p=1" using order_pderiv[OF pnz root] by (simp only: orderzero)
 show ?thesis by (simp only: rootMultiplicity_eq_order[OF pnz] order)
qed

lemma rootMultiplicity_expand_at_nonzero:
 fixes rho::nat and r::"complex poly" and c::complex
 assumes rho: "0<rho" and c: "c\<noteq>0" and r: "r\<noteq>0"
 shows "rootMultiplicity c (pcompose r ([:0,1:]^rho))=rootMultiplicity (c^rho) r"
proof -
 let ?j="order (c^rho) r"
 let ?B="[:0,1:]^rho-[:c^rho:]"
 obtain u where factor: "r=[:-(c^rho),1:]^?j*u" and und: "\<not>[:-(c^rho),1:] dvd u"
   using order_decomp[OF r, of "c^rho"] by blast
 have unz: "poly u (c^rho)\<noteq>0" using und by (simp add: poly_eq_0_iff_dvd)
 have expand_eval: "poly (pcompose u ([:0,1:]^rho)) c\<noteq>0" using unz by (simp add: poly_pcompose)
 have expand_nz: "pcompose u ([:0,1:]^rho)\<noteq>0" using expand_eval by auto
 have composed: "pcompose r ([:0,1:]^rho)=pcompose ([:-(c^rho),1:]^?j*u) ([:0,1:]^rho)"
   by (rule arg_cong[OF factor])
 have linear_substitution: "pcompose [:-(c^rho),1:] ([:0,1:]^rho)=?B"
   by (simp add: pcompose_pCons one_pCons diff_conv_add_uminus minus_pCons add.commute)
 have factor_expand: "pcompose r ([:0,1:]^rho)=?B^?j*pcompose u ([:0,1:]^rho)"
   by (simp only: composed pcompose_mult native_expand_power linear_substitution)
 have Bdegree: "degree (?B::complex poly)=rho"
   using degree_add_eq_left[where p="[:0,1:]^rho::complex poly" and q="-[:c^rho:]"] rho
   by (simp add: degree_power_eq diff_conv_add_uminus)
 have Bnz: "?B\<noteq>0" using Bdegree rho by auto
 have product: "?B^?j*pcompose u ([:0,1:]^rho)\<noteq>0" using Bnz expand_nz by simp
 have uzero: "rootMultiplicity c (pcompose u ([:0,1:]^rho))=0"
   by (simp add: rootMultiplicity_eq_order[OF expand_nz] order_eq_0_iff[OF expand_nz] expand_eval)
 show ?thesis by (simp only: factor_expand native_rootMultiplicity_mult[OF product]
   native_rootMultiplicity_power X_pow_sub_C_rootMultiplicity_one_at_nonzero[OF rho c]
   uzero rootMultiplicity_eq_order[OF r]; simp)
qed

section \<open>Multiplicity Transport\<close>

lemma dvd_of_forall_rootMultiplicity_le:
  fixes p q :: "complex poly"
  assumes hp: "p \<noteq> 0"
    and h: "\<And>a. rootMultiplicity a p \<le> rootMultiplicity a q"
  shows "p dvd q"
proof (cases "q=0")
  case True
  then show ?thesis by simp
next
  case False
  have roots: "proots p \<subseteq># proots q"
    using h by (simp add: subseteq_mset_def rootMultiplicity_eq_count_proots)
  have product: "(\<Prod>x\<in>#proots p. [:-x,1:]) dvd (\<Prod>x\<in>#proots q. [:-x,1:])"
    by (rule prod_mset_subset_imp_dvd, rule image_mset_subseteq_mono, rule roots)
  have "smult (lead_coeff p) (\<Prod>x\<in>#proots p. [:-x,1:]) dvd
    smult (lead_coeff q) (\<Prod>x\<in>#proots q. [:-x,1:])"
    using product hp False by (simp add: smult_dvd_iff dvd_smult_iff)
  then show ?thesis by (simp only: complex_poly_decompose_multiset)
qed

lemma rootMultiplicity_comp_C_mul_X:
  fixes p :: "complex poly"
  assumes hp: "p \<noteq> 0" and hc: "c \<noteq> 0"
  shows "rootMultiplicity b (pcompose p [:0,c:]) = rootMultiplicity (c*b) p"
proof -
  let ?q = "pcompose p [:0,c:]"
  have hq: "?q \<noteq> 0"
  proof
    assume q0: "?q=0"
    have "pcompose ?q [:0,inverse c:] = p"
      by (rule comp_C_mul_X_comp_C_inv_mul_X[OF hc])
    with q0 hp show False by simp
  qed
  show ?thesis
  proof (rule antisym)
    let ?m = "rootMultiplicity b ?q"
    have d: "[:-b,1:] ^ ?m dvd ?q"
      using hq by (simp add: Polynomial.order_divides rootMultiplicity_eq_order)
    have d': "[:- (b / inverse c),1:] ^ ?m dvd pcompose ?q [:0,inverse c:]"
      by (rule pow_dvd_comp_C_mul_X) (use hc d in auto)
    have dp: "[:- (c*b),1:] ^ ?m dvd p"
      using d' comp_C_mul_X_comp_C_inv_mul_X[OF hc, of p]
      by (simp add: divide_inverse mult.commute)
    show "rootMultiplicity b ?q \<le> rootMultiplicity (c*b) p"
      using dp hp by (simp add: Polynomial.order_divides rootMultiplicity_eq_order)
  next
    let ?m = "rootMultiplicity (c*b) p"
    have d: "[:- (c*b),1:] ^ ?m dvd p"
      using hp by (simp add: Polynomial.order_divides rootMultiplicity_eq_order)
    have d': "[:- ((c*b)/c),1:] ^ ?m dvd ?q"
      by (rule pow_dvd_comp_C_mul_X[OF hc d])
    have dq: "[:-b,1:] ^ ?m dvd ?q" using d' hc by simp
    show "rootMultiplicity (c*b) p \<le> rootMultiplicity b ?q"
      using dq hq by (simp add: Polynomial.order_divides rootMultiplicity_eq_order)
  qed
qed

lemma rootMultiplicity_le_two:
  fixes r :: "complex poly"
  assumes hr0: "poly r 0 \<noteq> 0" and ht: "termCount (r ^ 2) \<le> 6"
  shows "rootMultiplicity a r \<le> 2"
proof -
  have hr: "r \<noteq> 0" using hr0 by auto
  show ?thesis
  proof (cases "a=0")
    case True
    have "Polynomial.order 0 r = 0" by (rule Polynomial.order_0I[OF hr0])
    then show ?thesis using True hr by (simp add: rootMultiplicity_eq_order)
  next
    case False
    have hr2: "r ^ 2 \<noteq> 0" using hr by simp
    have bound: "Polynomial.order a (r ^ 2) < termCount (r ^ 2)"
      by (rule Sparse_Polynomial_Rigidity.rootMultiplicity_lt_termCount[OF hr2 False])
    have twice: "Polynomial.order a (r ^ 2) = 2 * rootMultiplicity a r"
      using hr
        by (simp add: power2_eq_square Polynomial.order_mult rootMultiplicity_eq_order; arith)
    show ?thesis using bound ht twice by arith
  qed
qed

section \<open>Classification Structure\<close>

lemma structure_multiplicity_pos:
  assumes "p \<noteq> 0"
  shows "0 < rootMultiplicity a p \<longleftrightarrow> poly p a = 0"
  using assms by (simp add: rootMultiplicity_eq_order order_gt_0_iff)

lemma structure_multiplicity_nonroot:
  "poly p a \<noteq> 0 \<Longrightarrow> rootMultiplicity a p = 0"
  by (simp add: rootMultiplicity_def order_0I)

lemma structure_multiplicity_mult:
  assumes "p*q \<noteq> 0"
  shows "rootMultiplicity a (p*q) = rootMultiplicity a p + rootMultiplicity a q"
  using assms by (simp add: rootMultiplicity_eq_order order_mult)

lemma Comp_exists_double_root:
  assumes h: "Comp rho s r f" and hs: "s<rho"
    and hr0: "poly r 0=1" and hr: "0<degree r"
  shows "\<exists>a. 2 \<le> rootMultiplicity a r"
proof (rule ccontr)
  assume neg: "\<not> (\<exists>a. 2 \<le> rootMultiplicity a r)"
  have hf: "0<degree f" by (rule Comp_natDegree_f_pos[OF h hs hr0 hr])
  have rnz: "r\<noteq>0" and fnz: "f\<noteq>0" using hr hf by auto
  have dvd: "r dvd f"
  proof (rule dvd_of_forall_rootMultiplicity_le[OF rnz])
    fix a
    show "rootMultiplicity a r \<le> rootMultiplicity a f"
    proof (cases "poly r a=0")
      case True
      have "poly f a=0" by (rule Comp_isRoot_f[OF h hs hr0 True])
      then have "0<rootMultiplicity a f" using structure_multiplicity_pos[OF fnz] by blast
      moreover have "rootMultiplicity a r < 2" using neg by (meson not_le)
      ultimately show ?thesis by arith
    next
      case False
      then show ?thesis by (simp add: structure_multiplicity_nonroot)
    qed
  qed
  have "degree r \<le> degree f" by (rule dvd_imp_degree_le[OF dvd fnz])
  moreover have "degree f < degree r" by (rule Comp_natDegree_f_lt[OF h hs hr hf])
  ultimately show False by simp
qed

lemma Comp_eq_X_sub_one_mul:
  assumes h: "Comp rho s r f" and hs: "s<rho"
    and hr0: "poly r 0=1" and hr: "0<degree r"
    and h1: "rootMultiplicity 1 r=2"
    and hother: "\<And>a. a\<noteq>1 \<Longrightarrow> rootMultiplicity a r \<le> 1"
  shows "r = [:-1,1:] * f"
proof -
  have hf: "0<degree f" by (rule Comp_natDegree_f_pos[OF h hs hr0 hr])
  have rnz: "r\<noteq>0" and fnz: "f\<noteq>0" using hr hf by auto
  have gnz: "[:-1,1:]*f\<noteq>0" using fnz
    by (simp add: mult_eq_0_iff del: mult_pCons_left mult_pCons_right)
  have dvd: "r dvd [:-1,1:]*f"
  proof (rule dvd_of_forall_rootMultiplicity_le[OF rnz])
    fix a
    have mult: "rootMultiplicity a ([:-1,1:]*f) =
      rootMultiplicity a [:-1,1:] + rootMultiplicity a f"
      by (rule structure_multiplicity_mult[OF gnz])
    show "rootMultiplicity a r \<le> rootMultiplicity a ([:-1,1:]*f)"
    proof (cases "a=1")
      case True
      have "poly r 1=0" using h1 structure_multiplicity_pos[OF rnz, of 1] by simp
      then have "poly f 1=0" by (rule Comp_isRoot_f[OF h hs hr0])
      then have pos: "0<rootMultiplicity 1 f" using structure_multiplicity_pos[OF fnz] by blast
      have one: "rootMultiplicity 1 ([:-1,1:]::complex poly)=1"
        by (simp add: rootMultiplicity_eq_count_proots proots_linear_factor)
      show ?thesis using True mult pos h1 one by arith
    next
      case False
      have bound: "rootMultiplicity a r \<le> 1" by (rule hother[OF False])
      show ?thesis
      proof (cases "poly r a=0")
        case True
        have "poly f a=0" by (rule Comp_isRoot_f[OF h hs hr0 True])
        then have "0<rootMultiplicity a f" using structure_multiplicity_pos[OF fnz] by blast
        with bound mult show ?thesis by arith
      next
        case False
        then show ?thesis by (simp add: structure_multiplicity_nonroot)
      qed
    qed
  qed
  obtain q where q: "[:-1,1:]*f = r*q" using dvd by (elim dvdE)
  have qnz: "q\<noteq>0" using q gnz by auto
  have deg1: "degree ([:-1,1:]*f) = 1+degree f"
    using fnz by (simp add: degree_mult_eq del: mult_pCons_left mult_pCons_right)
  have deg2: "degree ([:-1,1:]*f) = degree r+degree q"
    by (simp only: q degree_mult_eq[OF rnz qnz])
  have lt: "degree f<degree r" by (rule Comp_natDegree_f_lt[OF h hs hr hf])
  have "degree q=0" using deg1 deg2 lt by arith
  then obtain c where qc: "q=[:c:]" by (elim degree_eq_zeroE)
  have f0: "poly f 0 = -1" by (rule Comp_f_eval_zero[OF h hr0])
  have "poly ([:-1,1:]*f) 0 = poly (r*q) 0" using q by simp
  then have "c=1" by (simp add: qc hr0 f0)
  with q qc show ?thesis by simp
qed

section \<open>Coefficient Recurrence\<close>

lemma recurrence_degree_identity:
  fixes rho s e L :: nat
  assumes "s<rho" "e=L+1" "(rho-s)*e=1+rho*L"
  shows "rho=s*e+1"
proof -
  have "rho*e = ((rho-s)+s)*e" using assms by simp
  also have "... = (rho-s)*e+s*e" by (simp add: algebra_simps)
  also have "... = 1+rho*L+s*e" by (simp only: assms(3))
  finally show ?thesis using assms(2) by (simp add: algebra_simps)
qed

lemma recurrence_complex_denominator:
  "(1+of_nat s*(of_nat j+1)::complex)\<noteq>0"
proof -
  have nonneg: "(0::real)\<le>of_nat s*(of_nat j+1)" by (intro mult_nonneg_nonneg) simp_all
  have "(1+of_nat s*(of_nat j+1)::real)>0" using nonneg by arith
  moreover have cast: "(1+of_nat s*(of_nat j+1)::complex) = of_real (1+of_nat s*(of_nat j+1)::real)"
    by simp
  ultimately show ?thesis by (simp only: cast of_real_eq_0_iff; linarith)
qed

lemma recurrence_identifies_coefficients:
  fixes f :: "complex poly"
  assumes init: "coeff f 0=-1"
    and rec: "\<And>j. (1+of_nat s*(of_nat j+1))*coeff f (j+1) =
      -(of_nat s*(of_nat L-of_nat j))*coeff f j+(if j=0 then 1 else 0)"
  shows "coeff f j = of_real (recSeq s L j)"
proof (induction j)
  case 0
  then show ?case by (simp add: init)
next
  case (Suc j)
  have den: "(1+of_nat s*(of_nat j+1)::complex)\<noteq>0"
    by (rule recurrence_complex_denominator)
  have cast: "(of_real (recSeq s L (Suc j))::complex) =
    (-(of_nat s*(of_nat L-of_nat j))*of_real(recSeq s L j)+(if j=0 then 1 else 0)) /
      (1+of_nat s*(of_nat j+1))"
    by simp
  have eq: "(1+of_nat s*(of_nat j+1))*coeff f (Suc j) =
      -(of_nat s*(of_nat L-of_nat j))*of_real(recSeq s L j)+(if j=0 then 1 else 0)"
    using rec[of j] by (simp only: Suc_eq_plus1 Suc.IH)
  have quotient: "coeff f (Suc j) =
    (-(of_nat s*(of_nat L-of_nat j))*of_real(recSeq s L j)+(if j=0 then 1 else 0)) /
      (1+of_nat s*(of_nat j+1))"
    using eq by (simp only: nonzero_eq_divide_eq[OF den] mult.commute)
  show ?case by (rule trans[OF quotient cast[symmetric]])
qed


lemma recurrence_difference_sign:
  assumes hs: "1\<le>s" and hL: "1\<le>L"
  defines "y \<equiv> \<lambda>k. if k=0 then 1 else recSeq s L (k-1)-recSeq s L k"
  shows "\<forall>k\<le>L+1. 0 < (-1::real)^k*y k"
proof (intro allI impI)
  fix k assume hk: "k\<le>L+1"
  show "0<(-1::real)^k*y k"
  proof (cases k)
    case 0 then show ?thesis by (simp add: y_def)
  next
    case (Suc j)
    have jL: "j\<le>L" using hk Suc by arith
    have first: "0<(-1::real)^(j+1)*recSeq s L j"
      using recSeq_sign[OF hs hL] jL by blast
    have second: "0\<le>(-1::real)^(j+1+1)*recSeq s L (j+1)"
    proof (cases "j+1\<le>L")
      case True
      then show ?thesis using recSeq_sign[OF hs hL] by fastforce
    next
      case False
      then have z: "recSeq s L (j+1)=0" using recSeq_eq_zero[OF hL, where s=s] by (meson not_le)
      show ?thesis by (simp only: z mult_zero_right; rule order_refl)
    qed
    have expand: "(-1::real)^(j+1)*(recSeq s L j-recSeq s L (j+1)) =
      (-1)^(j+1)*recSeq s L j+(-1)^(j+1+1)*recSeq s L (j+1)"
      by (simp only: power_add power_one_right; algebra)
    have "0<(-1::real)^(j+1)*(recSeq s L j-recSeq s L (j+1))"
      using first second by (simp only: expand; linarith)
    then show ?thesis by (simp add: Suc y_def del: recSeq.simps)
  qed
qed


lemma companion_factor_reduction:
  assumes h: "Comp rho s r f" and fact: "r=[:-1,1:]*f" and fnz: "f\<noteq>0"
  shows "[:of_nat rho-of_nat s:] * ([:0,1:]*f + [:0,1:]*euler f-euler f) =
    (f+[:of_nat rho:]*euler f+1)*[:0,1:]-(f+[:of_nat rho:]*euler f+1)"
proof -
  let ?A = "[:of_nat rho-of_nat s:]::complex poly"
  let ?B = "[:of_nat rho:]::complex poly"
  let ?X = "[:0,1:]::complex poly"
  let ?D = "pderiv f"
  let ?U = "?A*(?X*f+?X*euler f-euler f)"
  let ?V = "(f+?B*euler f+1)*?X-(f+?B*euler f+1)"
  have ef: "euler f = ?X*?D" by (simp add: euler_def monom_altdef)
  have lin: "[:-1,1:] = (?X-1)" by (simp add: one_pCons)
  have deriv: "pderiv ([:-1,1:]::complex poly)=1" by (simp add: pderiv_pCons)
  have e: "?A*?X*f*(f+[:-1,1:]*?D) = (f+?B*?X*?D+1)*([:-1,1:]*f)"
    using h unfolding Comp_def
      by (simp only: fact pderiv_mult deriv mult_1_left mult_1_right add.commute)
  have left: "?A*?X*f*(f+[:-1,1:]*?D) = ?U*f"
    by (simp only: lin ef; algebra)
  have right: "(f+?B*?X*?D+1)*([:-1,1:]*f) = ?V*f"
    by (simp only: lin ef; algebra)
  have "?U*f=?V*f" using e by (simp only: left right)
  then show ?thesis by (simp only: mult_right_cancel[OF fnz])
qed


lemma reduced_equation_coefficients:
  fixes f :: "complex poly"
  assumes red: "[:of_nat rho-of_nat s:] * ([:0,1:]*f + [:0,1:]*euler f-euler f) =
    (f+[:of_nat rho:]*euler f+1)*[:0,1:]-(f+[:of_nat rho:]*euler f+1)"
    and rho: "rho=s*(L+1)+1"
  shows "(1+of_nat s*(of_nat j+1))*coeff f (j+1) =
    -(of_nat s*(of_nat L-of_nat j))*coeff f j+(if j=0 then 1 else 0)"
proof -
  let ?R = "of_nat rho::complex"
  let ?S = "of_nat s::complex"
  let ?J = "of_nat j::complex"
  let ?L = "of_nat L::complex"
  let ?z = "coeff f j"
  let ?w = "coeff f (j+1)"
  let ?d = "if j=0 then 1 else 0::complex"
  have cast: "?R=?S*(?L+1)+1" by (simp add: rho algebra_simps)
  have e: "(?R-?S)*((?J+1)*?z-(?J+1)*?w) =
      (1+?R*?J)*?z+?d-(1+?R*(?J+1))*?w"
    using arg_cong[OF red, of "\<lambda>p. coeff p (j+1)"]
    by (simp add: coeff_euler coeff_pCons' algebra_simps)
  have identity: "(1+?S*(?J+1))*?w - (- (?S*(?L-?J))*?z+?d) =
    (?R-?S)*((?J+1)*?z-(?J+1)*?w) - ((1+?R*?J)*?z+?d-(1+?R*(?J+1))*?w)"
    by (simp only: cast; algebra)
  have "(1+?S*(?J+1))*?w - (- (?S*(?L-?J))*?z+?d)=0"
    by (simp only: identity e diff_self)
  then show ?thesis by simp
qed

section \<open>Unique Double Root\<close>

lemma eval_ofReal_map_ofRealHom:
  fixes q :: "real poly" and x :: real
  shows "poly (map_poly of_real q) (of_real x) = (of_real (poly q x) :: complex)"
  by (simp add: poly_altdef degree_map_poly coeff_map_poly)

lemma real_of_map_conj_eq:
  fixes p :: "complex poly"
  assumes hp: "map_poly cnj p = p"
  shows "Im (coeff p n) = 0"
  using arg_cong[OF hp, of "\<lambda>q. coeff q n"]
  by (simp add: coeff_map_poly cnj_eq_self_iff_Im_zero)

lemma unique_double_of_real_deriv:
  fixes p :: "real poly"
  shows "pderiv (map_poly of_real p) = (map_poly of_real (pderiv p) :: complex poly)"
  by (rule poly_eqI) (simp add: coeff_pderiv coeff_map_poly)

lemma Comp_eq_of_double_roots:
  assumes h: "Comp rho s r f" and hs: "1 \<le> s" and hsr: "s < rho"
    and hr0: "poly r 0 = 1" and hr: "0 < degree r" and ht: "termCount (r ^ 2) \<le> 6"
    and ha: "2 \<le> rootMultiplicity alpha r" and hb: "2 \<le> rootMultiplicity beta r"
  shows "alpha = beta"
proof (rule ccontr)
  assume hab: "alpha \<noteq> beta"
  have rnz: "r \<noteq> 0" using hr0 by auto
  have hf: "0 < degree f" by (rule Comp_natDegree_f_pos[OF h hsr hr0 hr])
  have nonzero: "gamma \<noteq> 0" if hm: "2 \<le> rootMultiplicity gamma r" for gamma
  proof -
    have "0 < Polynomial.order gamma r" using hm rnz
      by (simp add: rootMultiplicity_eq_order)
    then have "poly r gamma = 0" using order_gt_0_iff[OF rnz] by simp
    then show ?thesis using hr0 by auto
  qed
  have an: "alpha \<noteq> 0" by (rule nonzero[OF ha])
  have bn: "beta \<noteq> 0" by (rule nonzero[OF hb])
  have fourth: "([:0,1:] - [:gamma:]) ^ 4 dvd r ^ 2"
    if hm: "2 \<le> rootMultiplicity gamma r" for gamma
  proof -
    have d: "[:-gamma,1:] ^ 2 dvd r"
      using hm rnz by (simp add: Polynomial.order_divides rootMultiplicity_eq_order)
    have "([:-gamma,1:] ^ 2) ^ 2 dvd r ^ 2" by (rule dvd_power_same[OF d])
    then show ?thesis by (simp add: power_mult[symmetric])
  qed
  have a4: "([:0,1:] - [:alpha:]) ^ 4 dvd r ^ 2" by (rule fourth[OF ha])
  have b4: "([:0,1:] - [:beta:]) ^ 4 dvd r ^ 2" by (rule fourth[OF hb])
  have s1: "coeff (r ^ 2) 0 = 1" using hr0 by (simp add: poly_0_coeff_0[symmetric])
  have rigid: "\<And>z :: complex. (\<And>n. n \<in> sparse_support (r ^ 2) \<Longrightarrow> z ^ n = 1) \<Longrightarrow> z = 1"
    using Comp_sq_support_rigid[OF h hsr hr0 hr] by blast
  have t4: "4 < termCount (r ^ 2)"
    by (rule pow_dvd_imp_lt_termCount[OF _ an a4]) (use rnz in simp)
  consider (five) "termCount (r ^ 2) = 5" | (six) "termCount (r ^ 2) = 6"
    using t4 ht by linarith
  then show False
  proof cases
    case five
    have "alpha = beta" by (rule eq_of_five_terms[OF five _ rigid bn a4 b4]) (simp add: s1)
    with hab show False by contradiction
  next
    case six
    note normal = six_term_two_roots[OF six s1 rigid an hab a4 b4]
    have roots: "\<And>gamma. ([:0,1:] - [:gamma:]) ^ 4 dvd r ^ 2 \<Longrightarrow>
      gamma = alpha \<or> gamma = beta" using normal by blast
    obtain c :: complex where cnz: "c \<noteq> 0"
      and real_square: "\<forall>n. Im (coeff (pcompose (r ^ 2) [:0,c:]) n) = 0"
      and ac: "Im (alpha / c) \<noteq> 0" and bc: "beta / c = cnj (alpha / c)"
      using normal by blast
    define r2 where "r2 = pcompose r [:0,c:]"
    define f2 where "f2 = pcompose f [:0,c:]"
    have h2: "Comp rho s r2 f2"
      unfolding r2_def f2_def by (rule Comp_comp_C_mul_X[OF h])
    have r20: "poly r2 0 = 1" by (simp add: r2_def eval_zero_comp_C_mul_X hr0)
    have r2nz: "r2 \<noteq> 0" using r20 by auto
    have real_sq: "\<And>n. Im (coeff (r2 ^ 2) n) = 0"
      using real_square by (simp add: r2_def pcompose_mult power2_eq_square)
    have conj_sq: "(map_poly cnj r2) ^ 2 = r2 ^ 2"
    proof -
      have eq: "map_poly cnj (r2 ^ 2) = r2 ^ 2"
        by (rule poly_eqI) (simp add: coeff_map_poly cnj_eq_self_iff_Im_zero real_sq)
      have "(map_poly cnj r2) ^ 2 = map_poly cnj (r2 ^ 2)"
        by (rule poly_eq_poly_eq_iff[THEN iffD1]) (simp add: fun_eq_iff)
      then show ?thesis using eq by simp
    qed
    have rconj: "map_poly cnj r2 = r2"
    proof -
      have alg: "(a-b)*(a+b) = a^2-b^2" for a b :: "complex poly"
        by (simp add: power2_eq_square algebra_simps)
      have prod: "(map_poly cnj r2-r2)*(map_poly cnj r2+r2)=0"
        by (simp only: alg conj_sq diff_self)
      show ?thesis
      proof (cases "map_poly cnj r2-r2=0")
        case True
        then show ?thesis by simp
      next
        case False
        with prod have sum: "map_poly cnj r2+r2=0" by auto
        have "(2::complex)=0" using arg_cong[OF sum, of "\<lambda>p. poly p 0"] r20 by simp
        then show ?thesis by simp
      qed
    qed
    have fconj: "map_poly cnj f2 = f2"
      by (rule Comp_unique[OF _ h2 r20]) (use Comp_map_conj[OF h2] rconj in simp)
    obtain F :: "real poly" where hF: "map_poly of_real F = f2"
      using exists_map_ofReal_eq[of f2] real_of_map_conj_eq[OF fconj] by blast
    obtain R :: "real poly" where hR: "map_poly of_real R = r2"
      using exists_map_ofReal_eq[of r2] real_of_map_conj_eq[OF rconj] by blast
    have evF: "\<And>x::real. poly f2 (of_real x) = of_real (poly F x)"
      by (simp only: hF[symmetric] eval_ofReal_map_ofRealHom)
    have evR: "\<And>x::real. poly r2 (of_real x) = of_real (poly R x)"
      by (simp only: hR[symmetric] eval_ofReal_map_ofRealHom)
    have evdF: "\<And>x::real. poly (pderiv f2) (of_real x) = of_real (poly (pderiv F) x)"
      by (simp only: hF[symmetric] unique_double_of_real_deriv eval_ofReal_map_ofRealHom)
    have simple: "rootMultiplicity (of_real x) r2 \<le> 1" for x :: real
    proof (rule ccontr)
      assume "\<not> rootMultiplicity (of_real x) r2 \<le> 1"
      then have htwo: "2 \<le> rootMultiplicity (c*of_real x) r"
        by (simp add: r2_def rootMultiplicity_comp_C_mul_X[OF rnz cnz])
      have roots_split: "c*of_real x=alpha \<or> c*of_real x=beta"
        by (rule roots[OF fourth[OF htwo]])
      have divc: "(c*of_real x)/c = (of_real x :: complex)" using cnz by simp
      consider (a) "c*of_real x=alpha" | (b) "c*of_real x=beta" using roots_split by blast
      then show False
      proof cases
        case a
        then have "alpha/c = of_real x" using divc by simp
        with ac show False by simp
      next
        case b
        then have "beta/c = of_real x" using divc by simp
        then have "cnj (alpha/c) = of_real x" using bc by simp
        then have "alpha/c = of_real x" by (metis complex_cnj_cnj complex_cnj_complex_of_real)
        with ac show False by simp
      qed
    qed
    have spos: "0 < (of_nat s :: real)" using hs by simp
    have rpos: "0 < (of_nat rho :: real)" using hs hsr by simp
    have slope: "\<forall>gamma. poly F gamma=0 \<longrightarrow> gamma*poly (pderiv F) gamma<0"
    proof (intro allI impI)
      fix gamma :: real
      assume fg: "poly F gamma=0"
      have f2g: "poly f2 (of_real gamma)=0" using fg by (simp add: evF)
      show "gamma*poly (pderiv F) gamma<0"
      proof (cases "poly r2 (of_real gamma)=0")
        case True
        have jpos: "0 < rootMultiplicity (of_real gamma) r2"
          using order_gt_0_iff[OF r2nz] True by (simp add: rootMultiplicity_eq_order[OF r2nz])
        have j: "rootMultiplicity (of_real gamma) r2=1" using simple[of gamma] jpos by arith
        have sl: "of_real gamma * poly (pderiv f2) (of_real gamma) *
          ((of_nat rho-of_nat s)*of_nat (rootMultiplicity (of_real gamma) r2)-of_nat rho)=1"
          using Comp_root_slope[OF h2 hsr r20 True] by blast
        have re: "gamma*poly (pderiv F) gamma * (-(of_nat s :: real))=1"
          using arg_cong[OF sl, of Re] by (simp add: j evdF)
        have pos: "0 < gamma*poly (pderiv F) gamma * (-(of_nat s :: real))"
          using re by simp
        have neg: "gamma*poly (pderiv F) gamma * (of_nat s :: real) < 0"
          using pos by simp
        show ?thesis using neg spos by (auto simp: mult_less_0_iff)
      next
        case False
        have sl: "of_nat rho * of_real gamma * poly (pderiv f2) (of_real gamma) = -1"
          by (rule Comp_slope_of_not_root[OF h2 f2g False])
        have re: "(of_nat rho :: real)*gamma*poly (pderiv F) gamma = -1"
          using arg_cong[OF sl, of Re] by (simp add: evdF)
        have neg: "(of_nat rho :: real) * (gamma*poly (pderiv F) gamma) < 0"
          using re by (simp add: mult.assoc[symmetric])
        show ?thesis using neg rpos by (auto simp: mult_less_0_iff)
      qed
    qed
    have F0: "poly F 0 < 0"
    proof -
      have "(of_real (poly F 0) :: complex) = -1"
        using Comp_f_eval_zero[OF h2 r20] evF[of 0] by simp
      then have "poly F 0 = -1" by (metis of_real_eq_iff of_real_minus of_real_1)
      then show ?thesis by simp
    qed
    have Fno: "\<forall>x. poly F x \<noteq> 0" by (rule forall_not_isRoot_of_slope_neg[OF F0 slope])
    have Rno: "\<forall>x. poly R x \<noteq> 0"
    proof (intro allI notI)
      fix x :: real
      assume rx: "poly R x=0"
      have rg: "poly r2 (of_real x)=0" using rx by (simp add: evR)
      have "poly f2 (of_real x)=0" by (rule Comp_isRoot_f[OF h2 hsr r20 rg])
      then have "poly F x=0" by (simp add: evF)
      with Fno show False by blast
    qed
    have Fe: "even (degree F)" by (rule even_natDegree_of_forall_not_isRoot[OF Fno])
    have Re: "even (degree R)" by (rule even_natDegree_of_forall_not_isRoot[OF Rno])
    have Fdeg: "degree F = degree f"
    proof -
      have "degree F = degree f2" by (simp only: hF[symmetric]) (simp add: degree_map_poly)
      also have "\<dots> = degree f" unfolding f2_def by (rule natDegree_comp_C_mul_X[OF cnz])
      finally show ?thesis .
    qed
    have Rdeg: "degree R = degree r"
    proof -
      have "degree R = degree r2" by (simp only: hR[symmetric]) (simp add: degree_map_poly)
      also have "\<dots> = degree r" unfolding r2_def by (rule natDegree_comp_C_mul_X[OF cnz])
      finally show ?thesis .
    qed
    have di: "(rho-s)*degree r = 1+rho*degree f" by (rule Comp_degree_identity[OF h hsr hr hf])
    have er: "even (degree r)" using Re Rdeg by simp
    have ef: "even (degree f)" using Fe Fdeg by simp
    have "even ((rho-s)*degree r)" using er by simp
    moreover have "odd (1+rho*degree f)" using ef by simp
    ultimately show False using di by simp
  qed
qed

section \<open>Coefficient Density\<close>

lemma Comp_termCount_sq_ge:
  assumes h: "Comp rho s r f" and hs: "1\<le>s" and hsR: "s<rho"
    and hr0: "poly r 0=1" and hr: "0<degree r"
    and h1: "rootMultiplicity 1 r=2"
    and hother: "\<And>a. a\<noteq>1 \<Longrightarrow> rootMultiplicity a r\<le>1"
  shows "rho=s*degree r+1 \<and> 2*degree r+1\<le>termCount(r^2) \<and>
    (\<forall>j. coeff f j=of_real(recSeq s (degree r-1) j))"
proof -
  let ?L = "degree f"
  have hf: "0<degree f" by (rule Comp_natDegree_f_pos[OF h hsR hr0 hr])
  have fnz: "f\<noteq>0" using hf by auto
  have fact: "r=[:-1,1:]*f" by (rule Comp_eq_X_sub_one_mul[OF h hsR hr0 hr h1 hother])
  have degr: "degree r=?L+1" using fnz
    by (simp add: fact degree_mult_eq add.commute del: mult_pCons_left mult_pCons_right)
  have hid: "(rho-s)*degree r=1+rho*?L"
    by (rule Comp_degree_identity[OF h hsR hr hf])
  have rho: "rho=s*degree r+1" by (rule recurrence_degree_identity[OF hsR degr hid])
  have red: "[:of_nat rho-of_nat s:] * ([:0,1:]*f + [:0,1:]*euler f-euler f) =
    (f+[:of_nat rho:]*euler f+1)*[:0,1:]-(f+[:of_nat rho:]*euler f+1)"
    by (rule companion_factor_reduction[OF h fact fnz])
  have rec: "(1+of_nat s*(of_nat j+1))*coeff f (j+1) =
    -(of_nat s*(of_nat ?L-of_nat j))*coeff f j+(if j=0 then 1 else 0)" for j
    by (rule reduced_equation_coefficients[OF red]) (simp only: rho degr)
  have f0: "coeff f 0=-1" using Comp_f_eval_zero[OF h hr0] by (simp add: poly_0_coeff_0)
  have coeffs: "coeff f j=of_real(recSeq s ?L j)" for j
    by (rule recurrence_identifies_coefficients[OF f0 rec])
  define y where "y = (\<lambda>k. if k=0 then 1 else recSeq s ?L (k-1)-recSeq s ?L k)"
  have ry: "coeff r k=of_real(y k)" for k
    by (cases k) (simp_all add: fact y_def coeffs)
  have hL: "1\<le>?L" using hf by arith
  have sign: "0<(-1::real)^k*y k" if "k\<le>degree r" for k
    using recurrence_difference_sign[OF hs hL] that
    by (simp add: y_def degr)
  have tail: "y k=0" if "degree r<k" for k
  proof -
    have "coeff r k=0" by (rule coeff_eq_0[OF that])
    then show ?thesis by (simp add: ry)
  qed
  have count: "2*degree r+1\<le>termCount(r^2)"
    by (rule alternating_square_support[OF ry sign tail])
  show ?thesis using rho count coeffs by (simp add: degr)
qed

section \<open>Scalar Classification\<close>

lemma classification_termCount_le_degree:
  fixes p :: "complex poly"
  shows "termCount p \<le> degree p+1"
proof -
  have "card(sparse_support p)\<le>card{..degree p}"
    by (rule card_mono) (simp_all add: sparse_support_subset)
  then show ?thesis by (simp add: termCount_def)
qed

lemma Comp_classification:
  assumes h: "Comp rho s r f" and hs: "1\<le>s" and hsR: "s<rho"
    and hr: "0<degree r" and hr0: "poly r 0=1"
    and ht: "termCount(r^2)\<le>6"
  shows "rho=2*s+1 \<and>
    (\<exists>lam::complex. lam\<noteq>0 \<and> r=(1-[:lam:]*[:0,1:])^2 \<and> f=[:lam:]*[:0,1:]-1) \<and>
    termCount(r^2)=5"
proof -
  have rnz: "r\<noteq>0" using hr by auto
  obtain a where ha: "2\<le>rootMultiplicity a r"
    using Comp_exists_double_root[OF h hsR hr0 hr] by blast
  have bound: "rootMultiplicity x r\<le>2" for x
    by (rule rootMultiplicity_le_two[OF _ ht]) (simp add: hr0)
  have ha2: "rootMultiplicity a r=2" using ha bound[of a] by arith
  have apos: "0<rootMultiplicity a r" using ha by arith
  have ar: "poly r a=0" using structure_multiplicity_pos[OF rnz] apos by blast
  have anz: "a\<noteq>0" using ar hr0 by auto
  have other: "rootMultiplicity b r\<le>1" if "b\<noteq>a" for b
  proof (rule ccontr)
    assume "\<not>rootMultiplicity b r\<le>1"
    then have "2\<le>rootMultiplicity b r" by arith
    then have "b=a" by (rule Comp_eq_of_double_roots[OF h hs hsR hr0 hr ht _ ha])
    with that show False by simp
  qed
  have deg2: "2\<le>degree r" using ha order_degree[OF rnz, of a]
    by (simp only: rootMultiplicity_eq_order[OF rnz]; arith)
  define R where "R=pcompose r [:0,a:]"
  define F where "F=pcompose f [:0,a:]"
  have hscaled: "Comp rho s R F" unfolding R_def F_def by (rule Comp_comp_C_mul_X[OF h])
  have R0: "poly R 0=1" by (simp add: R_def poly_pcompose hr0)
  have Rdeg: "degree R=degree r" unfolding R_def by (rule natDegree_comp_C_mul_X[OF anz])
  have Rpos: "0<degree R" using hr Rdeg by simp
  have Rcount: "termCount(R^2)=termCount(r^2)"
  proof -
    have "R^2=pcompose (r^2) [:0,a:]" by (simp add: R_def power2_eq_square pcompose_mult)
    then show ?thesis using termCount_comp_C_mul_X[OF anz, of "r^2"] by simp
  qed
  have Rone: "rootMultiplicity 1 R=2"
    by (simp add: R_def rootMultiplicity_comp_C_mul_X[OF rnz anz] ha2)
  have Rother: "rootMultiplicity b R\<le>1" if "b\<noteq>1" for b
  proof -
    have "a*b\<noteq>a" using anz that by auto
    then have "rootMultiplicity (a*b) r\<le>1" by (rule other)
    then show ?thesis by (simp add: R_def rootMultiplicity_comp_C_mul_X[OF rnz anz])
  qed
  have density: "rho=s*degree R+1 \<and> 2*degree R+1\<le>termCount(R^2) \<and>
    (\<forall>j. coeff F j=of_real(recSeq s (degree R-1) j))"
    by (rule Comp_termCount_sq_ge[OF hscaled hs hsR R0 Rpos Rone Rother])
  have degree: "degree r=2" using density Rcount Rdeg ht deg2 by arith
  have rho: "rho=2*s+1" using density Rdeg degree by (simp add: mult.commute)
  have coeffs: "coeff F j=of_real(recSeq s 1 j)" for j
    using density Rdeg degree by simp
  have v1: "recSeq s 1 1=1"
  proof -
    have "(0::real)<1+of_nat s" by simp
    then have "(1+of_nat s::real)\<noteq>0" by linarith
    then show ?thesis by (simp add: add.commute)
  qed
  have F: "F=[:-1,1:]"
  proof (rule poly_eqI)
    fix n
    show "coeff F n=coeff [:-1,1:] n"
    proof (cases n)
      case 0 then show ?thesis by (simp add: coeffs)
    next
      case (Suc j)
      show ?thesis
      proof (cases j)
        case 0
        have n1: "n=1" using Suc 0 by simp
        have c1: "coeff F 1=1" by (simp only: coeffs v1 of_real_1)
        show ?thesis using c1 by (simp add: n1 del: recSeq.simps)
      next
        case (Suc k)
        have tail: "\<forall>j>1. recSeq s 1 j=0" by (rule recSeq_eq_zero) simp
        have ngt: "1<n" using \<open>n=Suc j\<close> Suc by arith
        have z: "recSeq s 1 n=0" using tail ngt by blast
        show ?thesis by (simp only: coeffs z of_real_0; use \<open>n=Suc j\<close> Suc in simp)
      qed
    qed
  qed
  have R: "R=([:-1,1:]::complex poly)^2"
    using Comp_eq_X_sub_one_mul[OF hscaled hsR R0 Rpos Rone Rother] F
    by (simp add: power2_eq_square)
  have rinv: "r=pcompose R [:0,inverse a:]"
    by (simp add: R_def comp_C_mul_X_comp_C_inv_mul_X[OF anz])
  have finv: "f=pcompose F [:0,inverse a:]"
    by (simp add: F_def comp_C_mul_X_comp_C_inv_mul_X[OF anz])
  have rf: "r=(1-[:inverse a:]*[:0,1:])^2"
    by (simp add: rinv R power2_eq_square pcompose_mult pcompose_pCons one_pCons; algebra)
  have ff: "f=[:inverse a:]*[:0,1:]-1"
    by (simp add: finv F pcompose_pCons one_pCons)
  have upper: "termCount(r^2)\<le>5"
  proof -
    have "degree(R^2)=4" by (simp add: R power_mult[symmetric] degree_linear_power)
    then have "termCount(R^2)\<le>5" using classification_termCount_le_degree[of "R^2"] by simp
    then show ?thesis by (simp only: Rcount)
  qed
  have count: "termCount(r^2)=5" using density Rdeg Rcount degree upper by arith
  have form: "\<exists>lam::complex. lam\<noteq>0 \<and> r=(1-[:lam:]*[:0,1:])^2 \<and> f=[:lam:]*[:0,1:]-1"
    by (rule exI[of _ "inverse a"]) (use anz rf ff in auto)
  show ?thesis using rho form count by blast
qed

end
