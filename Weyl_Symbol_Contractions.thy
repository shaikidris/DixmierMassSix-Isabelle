theory Weyl_Symbol_Contractions
  imports Bivariate_Weighted_Symbols Weyl_PBW_Core Scalar_Companion_Classification
    "HOL-Computational_Algebra.Fundamental_Theorem_Algebra"
begin

text \<open>PBW contraction polynomials, Weyl symbol product and leading forms, face mass
geometry, grade convolution, and GGV statement interfaces.\<close>

section \<open>PBW Contraction Polynomials\<close>

definition coordinate_polynomial :: "(nat \<times> nat) set \<Rightarrow> ((nat \<times> nat) \<Rightarrow> 'a::field) \<Rightarrow> 'a bivariate" where
  "coordinate_polynomial S c = (\<Sum>p\<in>S. biv_monom (c p) (fst p) (snd p))"
definition contraction_term :: "((nat \<times> nat) \<Rightarrow> 'a::field) \<Rightarrow> ((nat \<times> nat) \<Rightarrow> 'a) \<Rightarrow> (nat \<times> nat) \<Rightarrow> (nat \<times> nat) \<Rightarrow> nat \<Rightarrow> 'a bivariate" where
  "contraction_term c d p q k = biv_monom
    (c p * d q * of_nat ((snd p choose k) * nat_desc_factorial (fst q) k))
    (fst p + fst q - k) (snd p + snd q - k)"
definition pbw_product_polynomial where
  "pbw_product_polynomial S T c d = (\<Sum>p\<in>S. \<Sum>q\<in>T. \<Sum>k\<le>min (fst q) (snd p). contraction_term c d p q k)"
definition first_contraction_polynomial where
  "first_contraction_polynomial S T c d = (\<Sum>p\<in>S. \<Sum>q\<in>T.
    biv_monom (c p * d q * of_nat (snd p) * of_nat (fst q))
      (fst p + fst q - 1) (snd p + snd q - 1))"
definition higher_contraction_polynomial where
  "higher_contraction_polynomial S T c d = (\<Sum>p\<in>S. \<Sum>q\<in>T.
    \<Sum>k\<in>{k. k\<le>min (fst q) (snd p) \<and> 1<k}. contraction_term c d p q k)"

lemma biv_dx_sum:
  "biv_dx (\<Sum>i\<in>S. f i) = (\<Sum>i\<in>S. biv_dx (f i))"
  by (rule biv_eqI) (simp add: biv_dx_coeff biv_coeff_sum sum_distrib_left)
lemma biv_dy_sum:
  "biv_dy (\<Sum>i\<in>S. f i) = (\<Sum>i\<in>S. biv_dy (f i))"
  by (rule biv_eqI) (simp add: biv_dy_coeff biv_coeff_sum sum_distrib_left)
lemma first_contraction_pair:
  "biv_monom (a*b*of_nat j*of_nat n) (i+n-1) (j+m-1) =
    biv_dy (biv_monom a i j) * biv_dx (biv_monom b n m)"
proof (cases "j=0 \<or> n=0")
  case True
  then show ?thesis by (auto simp: biv_dy_monom biv_dx_monom biv_mult_monom)
next
  case False
  then have x: "i+(n-1)=i+n-1" and y: "j-1+m=j+m-1" by arith+
  show ?thesis by (simp only: biv_dy_monom biv_dx_monom biv_mult_monom x y; simp add: algebra_simps)
qed
lemma first_contraction_derivative_product:
  "first_contraction_polynomial S T c d =
    biv_dy (coordinate_polynomial S c) * biv_dx (coordinate_polynomial T d)"
  by (simp only: first_contraction_polynomial_def coordinate_polynomial_def
      biv_dy_sum biv_dx_sum first_contraction_pair;
      simp only: sum_distrib_right; simp only: sum_distrib_left)
lemma first_contraction_sub_poisson:
  "first_contraction_polynomial S T c d - first_contraction_polynomial T S d c =
    biv_poisson (coordinate_polynomial S c) (coordinate_polynomial T d)"
  by (simp only: first_contraction_derivative_product biv_poisson_def mult.commute)


lemma contraction_term_zero:
  "contraction_term c d p q 0 =
    biv_monom (c p) (fst p) (snd p) * biv_monom (d q) (fst q) (snd q)"
  by (simp add: contraction_term_def biv_mult_monom)
lemma contraction_term_one:
  assumes "0 < min (fst q) (snd p)"
  shows "contraction_term c d p q 1 =
    biv_monom (c p * d q * of_nat (snd p) * of_nat (fst q))
      (fst p+fst q-1) (snd p+snd q-1)"
  by (simp add: contraction_term_def nat_desc_factorial.simps algebra_simps)
lemma contraction_sum_split:
  fixes f :: "nat \<Rightarrow> 'a::comm_monoid_add"
  shows "(\<Sum>k\<le>N. f k) = f 0 + (if N=0 then 0 else f 1) +
    (\<Sum>k\<in>{k. k\<le>N \<and> 1<k}. f k)"
proof (cases "N=0")
  case True
  have empty: "{k. k\<le>N \<and> 1<k} = {}" using True by auto
  show ?thesis unfolding empty by (simp add: True)
next
  case False
  let ?H = "{k. k\<le>N \<and> 1<k}"
  have fin: "finite ?H" by (rule finite_subset[of _ "{..N}"]) auto
  have set: "{..N} = {0,1} \<union> ?H" using False by auto
  have dis: "{0,1} \<inter> ?H = {}" by auto
  have f01: "finite {0,1::nat}" by simp
  show ?thesis unfolding set using False
    by (simp only: sum.union_disjoint[OF f01 fin dis]) simp
qed

lemma weighted_component_sum:
  "weighted_component rho sigma m (\<Sum>i\<in>S. f i) =
    (\<Sum>i\<in>S. weighted_component rho sigma m (f i))"
  by (induction S rule: infinite_finite_induct) (simp_all add: weighted_component_add)

lemma contraction_first_conditional:
  "(if min (fst q) (snd p)=0 then 0 else contraction_term c d p q 1) =
    biv_monom (c p*d q*of_nat (snd p)*of_nat (fst q))
      (fst p+fst q-1) (snd p+snd q-1)"
proof (cases "min (fst q) (snd p)=0")
  case True
  then have "fst q=0 \<or> snd p=0" by auto
  then show ?thesis using True by auto
next
  case False
  have pos: "0 < min (fst q) (snd p)" using False by arith
  show ?thesis by (simp only: False if_False contraction_term_one[OF pos])
qed
lemma pbw_product_split:
  "pbw_product_polynomial S T c d =
    coordinate_polynomial S c * coordinate_polynomial T d +
    first_contraction_polynomial S T c d + higher_contraction_polynomial S T c d"
  by (simp only: pbw_product_polynomial_def contraction_sum_split
      contraction_term_zero contraction_first_conditional sum.distrib
      coordinate_polynomial_def first_contraction_polynomial_def
      higher_contraction_polynomial_def;
      simp only: sum_distrib_right; simp only: sum_distrib_left)
lemma pbw_product_commutator:
  "pbw_product_polynomial S T c d - pbw_product_polynomial T S d c =
    biv_poisson (coordinate_polynomial S c) (coordinate_polynomial T d) +
    (higher_contraction_polynomial S T c d - higher_contraction_polynomial T S d c)"
  by (simp only: pbw_product_split first_contraction_derivative_product biv_poisson_def;
      simp add: algebra_simps)

lemma coordinate_polynomial_support_bound:
  assumes bound: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p \<le> m"
    and mem: "u \<in> biv_support (coordinate_polynomial S c)"
  shows "pair_weight rho sigma u \<le> m"
proof -
  have nz: "(\<Sum>p\<in>S. biv_coeff (biv_monom (c p) (fst p) (snd p)) (fst u) (snd u)) \<noteq> 0"
    using mem by (simp add: biv_support_def coordinate_polynomial_def biv_coeff_sum)
  obtain p where p: "p\<in>S" and val: "biv_coeff (biv_monom (c p) (fst p) (snd p)) (fst u) (snd u) \<noteq> 0"
    by (rule sum.not_neutral_contains_not_neutral[OF nz])
  have "u=p" using val by (auto simp: prod_eq_iff split: if_splits)
  then show ?thesis using bound[OF p] by simp
qed
lemma higher_contraction_top_zero:
  assumes pos: "0 < rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p \<le> m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q \<le> n"
  shows "weighted_component rho sigma (m+n-(rho+sigma))
    (higher_contraction_polynomial S T c d) = 0"
proof -
  have term_zero: "weighted_component rho sigma (m+n-(rho+sigma))
      (contraction_term c d p q k) = 0"
    if p: "p\<in>S" and q: "q\<in>T" and k: "k\<le>min (fst q) (snd p) \<and> 1<k" for p q k
  proof -
    have w: "pair_weight rho sigma (fst p+fst q-k,snd p+snd q-k) + int k*(rho+sigma) =
      pair_weight rho sigma p + pair_weight rho sigma q"
      using normal_contraction_weight[OF k[THEN conjunct1], of rho sigma "fst p" "snd q"]
      by (simp add: pair_weight_def algebra_simps)
    have drop: "rho+sigma < int k*(rho+sigma)"
    proof -
      have "1*(rho+sigma) < int k*(rho+sigma)"
        by (rule mult_strict_right_mono) (use k pos in auto)
      then show ?thesis by simp
    qed
    have neq: "pair_weight rho sigma (fst p+fst q-k,snd p+snd q-k) \<noteq> m+n-(rho+sigma)"
      using w drop cb[OF p] db[OF q] by arith
    show ?thesis by (simp only: contraction_term_def weighted_component_monom neq if_False)
  qed
  show ?thesis unfolding higher_contraction_polynomial_def
    by (simp only: weighted_component_sum; intro sum.neutral; intro ballI; rule sum.neutral;
      intro ballI; rule sum.neutral; intro ballI; rule term_zero; assumption?; simp_all)
qed
lemma pbw_product_commutator_top:
  assumes pos: "0 < rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p \<le> m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q \<le> n"
  shows "weighted_component rho sigma (m+n-(rho+sigma))
      (pbw_product_polynomial S T c d - pbw_product_polynomial T S d c) =
    biv_poisson (weighted_component rho sigma m (coordinate_polynomial S c))
      (weighted_component rho sigma n (coordinate_polynomial T d))"
proof -
  have h1:
    "weighted_component rho sigma (m+n-(rho+sigma)) (higher_contraction_polynomial S T c d)=0"
    by (rule higher_contraction_top_zero[OF pos cb db])
  have h2:
    "weighted_component rho sigma (m+n-(rho+sigma)) (higher_contraction_polynomial T S d c)=0"
    proof -
      have h:
        "weighted_component rho sigma (n+m-(rho+sigma)) (higher_contraction_polynomial T S d c)=0"
        by (rule higher_contraction_top_zero[OF pos db cb])
      show ?thesis using h by (simp only: add.commute)
    qed
  have cp: "\<And>u. u\<in>biv_support (coordinate_polynomial S c) \<Longrightarrow> pair_weight rho sigma u \<le> m"
    by (rule coordinate_polynomial_support_bound[OF cb])
  have dp: "\<And>u. u\<in>biv_support (coordinate_polynomial T d) \<Longrightarrow> pair_weight rho sigma u \<le> n"
    by (rule coordinate_polynomial_support_bound[OF db])
  have ph: "weighted_component rho sigma (m+n-(rho+sigma))
      (biv_poisson (coordinate_polynomial S c) (coordinate_polynomial T d)) =
      biv_poisson (weighted_component rho sigma m (coordinate_polynomial S c))
        (weighted_component rho sigma n (coordinate_polynomial T d))"
    by (rule poisson_weighted_component_of_bounds[OF cp dp])
  show ?thesis
    by (simp only: pbw_product_commutator weighted_component_add weighted_component_diff h1 h2
        diff_self add_0_right ph)
qed

section \<open>Weyl Symbol Product\<close>

lemma weyl_sum_closed:
  assumes "\<And>i. i\<in>S \<Longrightarrow> f i \<in> weyl_algebra"
  shows "(\<Sum>i\<in>S. f i) \<in> weyl_algebra"
  using assms unfolding weyl_algebra_def by (rule op_adjoin_sum)
lemma weyl_scalar_closed:
  "T\<in>weyl_algebra \<Longrightarrow> (\<lambda>p. smult c (T p)) \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_smult)
lemma weyl_composition_closed:
  "T\<in>weyl_algebra \<Longrightarrow> U\<in>weyl_algebra \<Longrightarrow> op_comp T U \<in> weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.comp)
lemma weyl_symbol_sum:
  assumes fin: "finite S"
    and mem: "\<And>i. i\<in>S \<Longrightarrow> f i \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "pbw_symbol (\<Sum>i\<in>S. f i) = (\<Sum>i\<in>S. pbw_symbol (f i))"
  using fin mem
proof (induction S rule: finite_induct)
  case empty
  then show ?case by (simp only: sum.empty pbw_symbol_zero)
next
  case (insert i S)
  have fi: "f i \<in> weyl_algebra" by (rule insert.prems) simp
  have fs: "\<And>j. j\<in>S \<Longrightarrow> f j \<in> weyl_algebra" by (rule insert.prems) simp
  have sum: "(\<Sum>j\<in>S. f j) \<in> weyl_algebra" by (rule weyl_sum_closed[OF fs])
  show ?case using insert.hyps insert.IH[OF fs]
    by (simp only: sum.insert insert.hyps weyl_symbol_add[OF fi sum])
qed
lemma biv_smult_monom:
  "smult [:a:] (biv_monom b i j) = biv_monom (a*b) i j"
  by (rule biv_eqI) simp
lemma symbol_composition_finite_coordinates:
  assumes fs: "finite S" and ft: "finite T"
  shows "pbw_symbol (op_comp (finite_normal_sum S c) (finite_normal_sum T d) :: 'a::field_char_0 poly_operator) =
    pbw_product_polynomial S T c d"
  unfolding finite_normal_sum_mul[OF fs ft] pbw_product_polynomial_def contraction_term_def
  by (simp add: weyl_symbol_sum fs ft weyl_sum_closed weyl_scalar_closed
      normal_monomial_in_weyl weyl_symbol_smult pbw_symbol_normal_monomial biv_smult_monom)
lemma symbol_finite_coordinates_polynomial:
  "finite S \<Longrightarrow> pbw_symbol (finite_normal_sum S c :: 'a::field_char_0 poly_operator) = coordinate_polynomial S c"
  by (simp only: pbw_symbol_finite_normal_sum coordinate_polynomial_def)

lemma symbol_commutator_top_component:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)"
    and Q: "Q\<in>weyl_algebra" and pos: "0 < rho+sigma"
    and pd: "weighted_degree rho sigma (pbw_symbol P) = bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q) = bot.Value n"
  shows "weighted_component rho sigma (m+n-(rho+sigma))
      (pbw_symbol (op_comp P Q - op_comp Q P)) =
    biv_poisson (weighted_component rho sigma m (pbw_symbol P))
      (weighted_component rho sigma n (pbw_symbol Q))"
proof -
  obtain c where fc: "finite {u. c u\<noteq>0}" and pc: "finite_normal_sum {u. c u\<noteq>0} c=P"
    and sc: "biv_support (pbw_symbol P)={u. c u\<noteq>0}"
    using symbol_support_finite_expansion[OF P] by blast
  obtain d where fd: "finite {u. d u\<noteq>0}" and qdrep: "finite_normal_sum {u. d u\<noteq>0} d=Q"
    and sd: "biv_support (pbw_symbol Q)={u. d u\<noteq>0}"
    using symbol_support_finite_expansion[OF Q] by blast
  let ?S = "{u. c u\<noteq>0}"
  let ?T = "{u. d u\<noteq>0}"
  have cb: "\<And>u. u\<in>?S \<Longrightarrow> pair_weight rho sigma u \<le> m"
    by (rule weighted_degree_support_bound[OF pd]) (simp only: sc)
  have db: "\<And>u. u\<in>?T \<Longrightarrow> pair_weight rho sigma u \<le> n"
    by (rule weighted_degree_support_bound[OF qd]) (simp only: sd)
  have sp: "pbw_symbol P = coordinate_polynomial ?S c"
    using symbol_finite_coordinates_polynomial[OF fc, of c] by (simp only: pc)
  have sq: "pbw_symbol Q = coordinate_polynomial ?T d"
    using symbol_finite_coordinates_polynomial[OF fd, of d] by (simp only: qdrep)
  have pq: "pbw_symbol (op_comp P Q) = pbw_product_polynomial ?S ?T c d"
    using symbol_composition_finite_coordinates[OF fc fd, of c d] by (simp only: pc qdrep)
  have qp: "pbw_symbol (op_comp Q P) = pbw_product_polynomial ?T ?S d c"
    using symbol_composition_finite_coordinates[OF fd fc, of d c] by (simp only: pc qdrep)
  show ?thesis
    by (simp only: weyl_symbol_sub[OF weyl_composition_closed[OF P Q] weyl_composition_closed[OF Q P]] pq qp sp sq;
        rule pbw_product_commutator_top[OF pos cb db])
qed

lemma pbw_product_top_component:
  assumes pos: "0<rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p \<le> m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q \<le> n"
  shows "weighted_component rho sigma (m+n) (pbw_product_polynomial S T c d) =
    weighted_component rho sigma m (coordinate_polynomial S c) *
    weighted_component rho sigma n (coordinate_polynomial T d)"
proof -
  have pair_top: "weighted_component rho sigma (m+n)
      (\<Sum>k\<le>min (fst q) (snd p). contraction_term c d p q k) =
    weighted_component rho sigma (m+n)
      (biv_monom (c p) (fst p) (snd p) * biv_monom (d q) (fst q) (snd q))"
    if p: "p\<in>S" and q: "q\<in>T" for p q
  proof -
    let ?v = "weighted_component rho sigma (m+n)
      (biv_monom (c p) (fst p) (snd p) * biv_monom (d q) (fst q) (snd q))"
    have term_eq: "weighted_component rho sigma (m+n) (contraction_term c d p q k) =
      (if k=0 then ?v else 0)" if k: "k\<le>min (fst q) (snd p)" for k
    proof (cases "k=0")
      case True
      then show ?thesis by (simp only: True contraction_term_zero if_True)
    next
      case False
      have kp: "0<k" using False by arith
      have less: "pair_weight rho sigma (fst p+fst q-k,snd p+snd q-k) <
        pair_weight rho sigma (fst p+fst q,snd p+snd q)"
        by (rule normal_contraction_weight_lt[OF pos k kp])
      have bound: "pair_weight rho sigma (fst p+fst q,snd p+snd q) \<le> m+n"
        using cb[OF p] db[OF q] by (simp add: pair_weight_def algebra_simps)
      have ne: "pair_weight rho sigma (fst p+fst q-k,snd p+snd q-k) \<noteq> m+n"
        using less bound by arith
      show ?thesis by (simp only: contraction_term_def weighted_component_monom ne False if_False)
    qed
    have sums: "(\<Sum>k\<le>min (fst q) (snd p). weighted_component rho sigma (m+n) (contraction_term c d p q k)) =
      (\<Sum>k\<le>min (fst q) (snd p). if k=0 then ?v else 0)"
      by (rule sum.cong) (simp_all add: term_eq)
    show ?thesis by (simp only: weighted_component_sum sums) simp
  qed
  have poly_top: "weighted_component rho sigma (m+n) (pbw_product_polynomial S T c d) =
      weighted_component rho sigma (m+n) (coordinate_polynomial S c * coordinate_polynomial T d)"
  proof -
    have eq: "(\<Sum>p\<in>S. \<Sum>q\<in>T. weighted_component rho sigma (m+n)
      (\<Sum>k\<le>min (fst q) (snd p). contraction_term c d p q k)) =
      (\<Sum>p\<in>S. \<Sum>q\<in>T. weighted_component rho sigma (m+n)
        (biv_monom (c p) (fst p) (snd p) * biv_monom (d q) (fst q) (snd q)))"
      by (intro sum.cong refl; rule pair_top; assumption)
    show ?thesis using eq
      by (simp only: pbw_product_polynomial_def coordinate_polynomial_def sum_distrib_right;
          simp only: sum_distrib_left weighted_component_sum)
  qed
  have cp: "\<And>u. u\<in>biv_support (coordinate_polynomial S c) \<Longrightarrow> pair_weight rho sigma u \<le> m"
    by (rule coordinate_polynomial_support_bound[OF cb])
  have dp: "\<And>u. u\<in>biv_support (coordinate_polynomial T d) \<Longrightarrow> pair_weight rho sigma u \<le> n"
    by (rule coordinate_polynomial_support_bound[OF db])
  show ?thesis by (simp only: poly_top weighted_component_product_of_bounds[OF cp dp])
qed

section \<open>Weighted Contraction Bounds\<close>

lemma contraction_term_support_bound:
  assumes pos: "0<rho+sigma" and k: "k\<le>min (fst q) (snd p)" and ell: "ell\<le>k"
    and p: "pair_weight rho sigma p\<le>m" and q: "pair_weight rho sigma q\<le>n"
    and u: "u\<in>biv_support (contraction_term c d p q k)"
  shows "pair_weight rho sigma u\<le>m+n-int ell*(rho+sigma)"
proof -
  have ue: "u=(fst p+fst q-k,snd p+snd q-k)"
    using u by (auto simp: contraction_term_def biv_support_def prod_eq_iff split: if_splits)
  have w: "pair_weight rho sigma (fst p+fst q-k,snd p+snd q-k)+int k*(rho+sigma) =
    pair_weight rho sigma p+pair_weight rho sigma q"
    using normal_contraction_weight[OF k, of rho sigma "fst p" "snd q"]
    by (simp add: pair_weight_def algebra_simps)
  have drop: "int ell*(rho+sigma)\<le>int k*(rho+sigma)"
    by (rule mult_right_mono) (use ell pos in auto)
  show ?thesis using p q w drop by (simp only: ue; arith)
qed
lemma contraction_family_support_bound:
  assumes fs: "finite S" and ft: "finite T"
    and fk: "\<And>p q. p\<in>S \<Longrightarrow> q\<in>T \<Longrightarrow> finite (K p q)"
    and kb: "\<And>p q k. p\<in>S \<Longrightarrow> q\<in>T \<Longrightarrow> k\<in>K p q \<Longrightarrow> k\<le>min (fst q) (snd p) \<and> ell\<le>k"
    and pos: "0<rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p\<le>m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q\<le>n"
    and u: "u\<in>biv_support (\<Sum>p\<in>S. \<Sum>q\<in>T. \<Sum>k\<in>K p q. contraction_term c d p q k)"
  shows "pair_weight rho sigma u\<le>m+n-int ell*(rho+sigma)"
proof (rule biv_support_weight_sum[OF fs _ u])
  fix p u assume p: "p\<in>S" and u: "u\<in>biv_support (\<Sum>q\<in>T. \<Sum>k\<in>K p q. contraction_term c d p q k)"
  show "pair_weight rho sigma u\<le>m+n-int ell*(rho+sigma)"
  proof (rule biv_support_weight_sum[OF ft _ u])
    fix q v assume q: "q\<in>T" and v: "v\<in>biv_support (\<Sum>k\<in>K p q. contraction_term c d p q k)"
    show "pair_weight rho sigma v\<le>m+n-int ell*(rho+sigma)"
    proof (rule biv_support_weight_sum[OF fk[OF p q] _ v])
      fix k w assume k: "k\<in>K p q" and w: "w\<in>biv_support (contraction_term c d p q k)"
      have b: "k\<le>min (fst q) (snd p) \<and> ell\<le>k" by (rule kb[OF p q k])
      show "pair_weight rho sigma w\<le>m+n-int ell*(rho+sigma)"
        by (rule contraction_term_support_bound[OF pos b[THEN conjunct1] b[THEN conjunct2] cb[OF p] db[OF q] w])
    qed
  qed
qed
lemma pbw_product_support_bound:
  assumes fs: "finite S" and ft: "finite T" and pos: "0<rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p\<le>m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q\<le>n"
    and u: "u\<in>biv_support (pbw_product_polynomial S T c d)"
  shows "pair_weight rho sigma u\<le>m+n"
proof -
  have h: "pair_weight rho sigma u\<le>m+n-int 0*(rho+sigma)"
    by (rule contraction_family_support_bound[OF fs ft _ _ pos cb db u[unfolded pbw_product_polynomial_def]]) auto
  then show ?thesis by simp
qed
lemma higher_contraction_support_bound:
  assumes fs: "finite S" and ft: "finite T" and pos: "0<rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p\<le>m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q\<le>n"
    and u: "u\<in>biv_support (higher_contraction_polynomial S T c d)"
  shows "pair_weight rho sigma u\<le>m+n-(rho+sigma)"
proof -
  have fin: "finite {k::nat. k\<le>min (fst q) (snd p) \<and> 1<k}" for p q
    by (rule finite_subset[of _ "{..min (fst q) (snd p)}"]) auto
  have h: "pair_weight rho sigma u\<le>m+n-int 1*(rho+sigma)"
    by (rule contraction_family_support_bound[OF fs ft _ _ pos cb db u[unfolded higher_contraction_polynomial_def]])
       (auto intro: fin)
  then show ?thesis by simp
qed

lemma poisson_support_bound:
  assumes p: "\<And>u. u\<in>biv_support p \<Longrightarrow> pair_weight rho sigma u\<le>m"
    and q: "\<And>u. u\<in>biv_support q \<Longrightarrow> pair_weight rho sigma u\<le>n"
    and u: "u\<in>biv_support (biv_poisson p q)"
  shows "pair_weight rho sigma u\<le>m+n-(rho+sigma)"
proof -
  have first: "pair_weight rho sigma v\<le>m+n-(rho+sigma)" if "v\<in>biv_support (biv_dy p*biv_dx q)" for v
  proof -
    have "pair_weight rho sigma v\<le>(m-sigma)+(n-rho)"
      by (rule biv_support_weight_product[OF biv_dy_support_weight[OF p] biv_dx_support_weight[OF q] that])
    then show ?thesis by arith
  qed
  have second: "pair_weight rho sigma v\<le>m+n-(rho+sigma)"
    if "v\<in>biv_support (biv_dx p*biv_dy q)" for v
  proof -
    have "pair_weight rho sigma v\<le>(m-rho)+(n-sigma)"
      by (rule biv_support_weight_product[OF biv_dx_support_weight[OF p] biv_dy_support_weight[OF q] that])
    then show ?thesis by arith
  qed
  show ?thesis by (rule biv_support_weight_diff[OF first second u[unfolded biv_poisson_def]])
qed

lemma pbw_commutator_support_bound:
  assumes fs: "finite S" and ft: "finite T" and pos: "0<rho+sigma"
    and cb: "\<And>p. p\<in>S \<Longrightarrow> pair_weight rho sigma p\<le>m"
    and db: "\<And>q. q\<in>T \<Longrightarrow> pair_weight rho sigma q\<le>n"
    and u: "u\<in>biv_support (pbw_product_polynomial S T c d-pbw_product_polynomial T S d c)"
  shows "pair_weight rho sigma u\<le>m+n-(rho+sigma)"
proof -
  have cp: "\<And>v. v\<in>biv_support (coordinate_polynomial S c) \<Longrightarrow> pair_weight rho sigma v\<le>m"
    by (rule coordinate_polynomial_support_bound[OF cb])
  have dp: "\<And>v. v\<in>biv_support (coordinate_polynomial T d) \<Longrightarrow> pair_weight rho sigma v\<le>n"
    by (rule coordinate_polynomial_support_bound[OF db])
  have first:
    "\<And>v. v\<in>biv_support (biv_poisson (coordinate_polynomial S c) (coordinate_polynomial T d)) \<Longrightarrow> pair_weight rho sigma v\<le>m+n-(rho+sigma)"
    by (rule poisson_support_bound[OF cp dp])
  have h1:
    "\<And>v. v\<in>biv_support (higher_contraction_polynomial S T c d) \<Longrightarrow> pair_weight rho sigma v\<le>m+n-(rho+sigma)"
    by (rule higher_contraction_support_bound[OF fs ft pos cb db])
  have h2: "pair_weight rho sigma v\<le>m+n-(rho+sigma)"
    if "v\<in>biv_support (higher_contraction_polynomial T S d c)" for v
    using higher_contraction_support_bound[OF ft fs pos db cb that] by (simp only: add.commute)
  have diff:
    "\<And>v. v\<in>biv_support (higher_contraction_polynomial S T c d-higher_contraction_polynomial T S d c) \<Longrightarrow> pair_weight rho sigma v\<le>m+n-(rho+sigma)"
    by (rule biv_support_weight_diff[OF h1 h2])
  show ?thesis by (rule biv_support_weight_add[OF first diff u[unfolded pbw_product_commutator]])
qed

lemma weyl_pair_coordinate_data:
  fixes P Q :: "'a::field_char_0 poly_operator"
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value n"
  shows "\<exists>S T c d. finite S \<and> finite T \<and> finite_normal_sum S c=P \<and> finite_normal_sum T d=Q \<and>
    (\<forall>u\<in>S. pair_weight rho sigma u\<le>m) \<and> (\<forall>u\<in>T. pair_weight rho sigma u\<le>n)"
proof -
  obtain c where fc: "finite {u. c u\<noteq>0}" and pc: "finite_normal_sum {u. c u\<noteq>0} c=P"
    and sc: "biv_support (pbw_symbol P)={u. c u\<noteq>0}"
    using symbol_support_finite_expansion[OF P] by blast
  obtain d where fd: "finite {u. d u\<noteq>0}" and qc: "finite_normal_sum {u. d u\<noteq>0} d=Q"
    and sd: "biv_support (pbw_symbol Q)={u. d u\<noteq>0}"
    using symbol_support_finite_expansion[OF Q] by blast
  have cb: "\<forall>u\<in>{u. c u\<noteq>0}. pair_weight rho sigma u\<le>m"
    by (intro ballI; rule weighted_degree_support_bound[OF pd]) (simp only: sc)
  have db: "\<forall>u\<in>{u. d u\<noteq>0}. pair_weight rho sigma u\<le>n"
    by (intro ballI; rule weighted_degree_support_bound[OF qd]) (simp only: sd)
  show ?thesis
    by (rule exI[of _ "{u. c u\<noteq>0}"]; rule exI[of _ "{u. d u\<noteq>0}"];
        rule exI[of _ c]; rule exI[of _ d]) (use fc fd pc qc cb db in blast)
qed

section \<open>Weyl Leading Forms\<close>

lemma symbol_mul_bound_and_top:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pos: "0<rho+sigma"
    and pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value n"
  shows "weighted_degree rho sigma (pbw_symbol (op_comp P Q)) \<le> bot.Value (m+n)"
    and "weighted_component rho sigma (m+n) (pbw_symbol (op_comp P Q)) =
      weighted_component rho sigma m (pbw_symbol P)*weighted_component rho sigma n (pbw_symbol Q)"
proof -
  obtain S T c d where fs: "finite S" and ft: "finite T" and pc: "finite_normal_sum S c=P"
    and qc: "finite_normal_sum T d=Q" and cb: "\<forall>u\<in>S. pair_weight rho sigma u\<le>m"
    and db: "\<forall>u\<in>T. pair_weight rho sigma u\<le>n"
    using weyl_pair_coordinate_data[OF P Q pd qd] by blast
  have cp: "\<And>u. u\<in>S \<Longrightarrow> pair_weight rho sigma u\<le>m" using cb by blast
  have dp: "\<And>u. u\<in>T \<Longrightarrow> pair_weight rho sigma u\<le>n" using db by blast
  have pq: "pbw_symbol (op_comp P Q)=pbw_product_polynomial S T c d"
    using symbol_composition_finite_coordinates[OF fs ft, of c d] by (simp only: pc qc)
  have sp: "pbw_symbol P=coordinate_polynomial S c"
    using symbol_finite_coordinates_polynomial[OF fs, of c] by (simp only: pc)
  have sq: "pbw_symbol Q=coordinate_polynomial T d"
    using symbol_finite_coordinates_polynomial[OF ft, of d] by (simp only: qc)
  show "weighted_degree rho sigma (pbw_symbol (op_comp P Q)) \<le> bot.Value (m+n)"
    unfolding pq
      by (rule weighted_degree_le_of_support_bound;
          rule pbw_product_support_bound[OF fs ft pos cp dp])
  show "weighted_component rho sigma (m+n) (pbw_symbol (op_comp P Q)) =
      weighted_component rho sigma m (pbw_symbol P)*weighted_component rho sigma n (pbw_symbol Q)"
    unfolding pq sp sq by (rule pbw_product_top_component[OF pos cp dp])
qed
lemma symbol_mul_degree_and_leading_form:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pos: "0<rho+sigma"
    and pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value n"
  shows "weighted_degree rho sigma (pbw_symbol (op_comp P Q)) = bot.Value (m+n) \<and>
    leading_form rho sigma (op_comp P Q)=leading_form rho sigma P*leading_form rho sigma Q"
proof -
  have bound: "weighted_degree rho sigma (pbw_symbol (op_comp P Q)) \<le> bot.Value (m+n)"
    by (rule symbol_mul_bound_and_top(1)[OF P Q pos pd qd])
  have top: "weighted_component rho sigma (m+n) (pbw_symbol (op_comp P Q)) =
      weighted_component rho sigma m (pbw_symbol P)*weighted_component rho sigma n (pbw_symbol Q)"
    by (rule symbol_mul_bound_and_top(2)[OF P Q pos pd qd])
  have nz: "weighted_component rho sigma (m+n) (pbw_symbol (op_comp P Q)) \<noteq> 0"
    using weighted_top_component_nonzero[OF pd] weighted_top_component_nonzero[OF qd]
    by (simp only: top mult_eq_0_iff; blast)
  have deg: "weighted_degree rho sigma (pbw_symbol (op_comp P Q))=bot.Value (m+n)"
    by (rule weighted_degree_eq_of_bound_component[OF bound nz])
  show ?thesis by (simp add: deg leading_form_def v_degree_def pd qd top)
qed
lemma symbol_commutator_degree_bound:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pos: "0<rho+sigma"
    and pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value n"
  shows "weighted_degree rho sigma (pbw_symbol (op_comp P Q-op_comp Q P)) \<le> bot.Value (m+n-(rho+sigma))"
proof -
  obtain S T c d where fs: "finite S" and ft: "finite T" and pc: "finite_normal_sum S c=P"
    and qc: "finite_normal_sum T d=Q" and cb: "\<forall>u\<in>S. pair_weight rho sigma u\<le>m"
    and db: "\<forall>u\<in>T. pair_weight rho sigma u\<le>n"
    using weyl_pair_coordinate_data[OF P Q pd qd] by blast
  have cp: "\<And>u. u\<in>S \<Longrightarrow> pair_weight rho sigma u\<le>m" using cb by blast
  have dp: "\<And>u. u\<in>T \<Longrightarrow> pair_weight rho sigma u\<le>n" using db by blast
  have pq: "pbw_symbol (op_comp P Q)=pbw_product_polynomial S T c d"
    using symbol_composition_finite_coordinates[OF fs ft, of c d] by (simp only: pc qc)
  have qp: "pbw_symbol (op_comp Q P)=pbw_product_polynomial T S d c"
    using symbol_composition_finite_coordinates[OF ft fs, of d c] by (simp only: pc qc)
  have comm:
    "pbw_symbol (op_comp P Q-op_comp Q P)=pbw_product_polynomial S T c d-pbw_product_polynomial T S d c"
    by (simp only: weyl_symbol_sub[OF weyl_composition_closed[OF P Q] weyl_composition_closed[OF Q P]] pq qp)
  show ?thesis unfolding comm
    by (rule weighted_degree_le_of_support_bound;
        rule pbw_commutator_support_bound[OF fs ft pos cp dp])
qed
lemma symbol_commutator_degree_and_leading_form:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pos: "0<rho+sigma"
    and pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value n"
    and br: "biv_poisson (weighted_component rho sigma m (pbw_symbol P))
      (weighted_component rho sigma n (pbw_symbol Q)) \<noteq> 0"
  shows "weighted_degree rho sigma (pbw_symbol (op_comp P Q-op_comp Q P))=bot.Value (m+n-(rho+sigma)) \<and>
    leading_form rho sigma (op_comp P Q-op_comp Q P)=biv_poisson (leading_form rho sigma P) (leading_form rho sigma Q)"
proof -
  have bound:
    "weighted_degree rho sigma (pbw_symbol (op_comp P Q-op_comp Q P)) \<le> bot.Value (m+n-(rho+sigma))"
    by (rule symbol_commutator_degree_bound[OF P Q pos pd qd])
  have top: "weighted_component rho sigma (m+n-(rho+sigma)) (pbw_symbol (op_comp P Q-op_comp Q P)) =
      biv_poisson (weighted_component rho sigma m (pbw_symbol P)) (weighted_component rho sigma n (pbw_symbol Q))"
    by (rule symbol_commutator_top_component[OF P Q pos pd qd])
  have nz:
    "weighted_component rho sigma (m+n-(rho+sigma)) (pbw_symbol (op_comp P Q-op_comp Q P)) \<noteq>0"
    unfolding top by (rule br)
  have deg:
    "weighted_degree rho sigma (pbw_symbol (op_comp P Q-op_comp Q P))=bot.Value (m+n-(rho+sigma))"
    by (rule weighted_degree_eq_of_bound_component[OF bound nz])
  show ?thesis by (simp add: deg leading_form_def v_degree_def pd qd top)
qed
lemma weighted_degree_of_nonzero_leading_form:
  assumes "leading_form rho sigma T \<noteq> 0"
  shows "weighted_degree rho sigma (pbw_symbol T)=bot.Value (v_degree rho sigma T)"
proof -
  have nz: "pbw_symbol T\<noteq>0" using assms by (auto simp: leading_form_def)
  have nb: "weighted_degree rho sigma (pbw_symbol T)\<noteq>bot.Bot" using nz by simp
  show ?thesis using nb
    by (cases "weighted_degree rho sigma (pbw_symbol T)") (simp_all add: v_degree_def)
qed
lemma leading_form_commutator:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pos: "0<rho+sigma"
    and br: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>0"
  shows "v_degree rho sigma (op_comp Q P-op_comp P Q)=v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma) \<and>
    leading_form rho sigma (op_comp Q P-op_comp P Q)=biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)"
proof -
  have qnz: "leading_form rho sigma Q\<noteq>0" using br by (auto simp: biv_poisson_def)
  have pnz: "leading_form rho sigma P\<noteq>0" using br by (auto simp: biv_poisson_def)
  have qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value (v_degree rho sigma Q)"
    by (rule weighted_degree_of_nonzero_leading_form[OF qnz])
  have pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value (v_degree rho sigma P)"
    by (rule weighted_degree_of_nonzero_leading_form[OF pnz])
  have b: "biv_poisson (weighted_component rho sigma (v_degree rho sigma Q) (pbw_symbol Q))
      (weighted_component rho sigma (v_degree rho sigma P) (pbw_symbol P))\<noteq>0"
    by (rule br[unfolded leading_form_def])
  note h = symbol_commutator_degree_and_leading_form[OF Q P pos qd pd b]
  show ?thesis using h by (simp add: v_degree_def)
qed

section \<open>Face Mass Geometry\<close>

definition weighted_homogeneous :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a::field bivariate \<Rightarrow> bool" where
  "weighted_homogeneous rho sigma m F \<longleftrightarrow> (\<forall>u\<in>biv_support F. pair_weight rho sigma u=m)"
lemma weighted_component_homogeneous:
  "weighted_homogeneous rho sigma m (weighted_component rho sigma m F)"
  by (auto simp: weighted_homogeneous_def weighted_component_support)
lemma weighted_component_support_subset:
  "biv_support (weighted_component rho sigma m (F::complex bivariate)) \<subseteq> biv_support F"
  by (simp only: weighted_component_support) auto
lemma face_grade_support_subset:
  assumes "T\<in>(weyl_algebra::complex poly_operator set)"
  shows "pair_grade ` biv_support (leading_form rho sigma T) \<subseteq> pair_grade ` biv_support (pbw_symbol T)"
  unfolding leading_form_def by (rule image_mono, rule weighted_component_support_subset)
lemma grade_injective_on_homogeneous_face:
  fixes F::"complex bivariate"
  assumes pos: "0<rho+sigma" and hom: "weighted_homogeneous rho sigma m F"
  shows "inj_on pair_grade (biv_support F)"
proof (rule inj_onI)
  fix p q assume p: "p\<in>biv_support F" and q: "q\<in>biv_support F"
    and grade: "pair_grade p=pair_grade q"
  have pw: "pair_weight rho sigma p=m" and qw: "pair_weight rho sigma q=m"
    using hom p q by (auto simp: weighted_homogeneous_def)
  have xi: "int (fst p)=int (fst q)+int (snd p)-int (snd q)"
    using grade by (simp only: pair_grade_def; arith)
  have expansion: "(rho+sigma)*(int (snd p)-int (snd q))=
      pair_weight rho sigma p-pair_weight rho sigma q"
    by (simp add: pair_weight_def xi algebra_simps)
  have prod: "(rho+sigma)*(int (snd p)-int (snd q))=0"
    using expansion pw qw by simp
  have nz: "rho+sigma\<noteq>0" using pos by arith
  have dy: "int (snd p)-int (snd q)=0" using prod nz by simp
  have sy: "snd p=snd q" using dy by simp
  have sx: "fst p=fst q" using grade sy by (simp add: pair_grade_def)
  show "p=q" using sx sy by (simp add: prod_eq_iff)
qed
lemma face_term_count_le_mass:
  assumes T: "T\<in>(weyl_algebra::complex poly_operator set)" and pos: "0<rho+sigma"
  shows "card (biv_support (leading_form rho sigma T))\<le>weyl_mass T"
proof -
  have hom: "weighted_homogeneous rho sigma (v_degree rho sigma T) (leading_form rho sigma T)"
    unfolding leading_form_def by (rule weighted_component_homogeneous)
  have inj: "inj_on pair_grade (biv_support (leading_form rho sigma T))"
    by (rule grade_injective_on_homogeneous_face[OF pos hom])
  have ce:
    "card (pair_grade ` biv_support (leading_form rho sigma T))=card (biv_support (leading_form rho sigma T))"
    by (rule card_image[OF inj])
  have bound:
    "card (pair_grade ` biv_support (leading_form rho sigma T))\<le>card (pair_grade ` biv_support (pbw_symbol T))"
    by (rule card_mono) (simp, rule face_grade_support_subset[OF T])
  show ?thesis using bound by (simp only: ce weyl_mass_def)
qed
lemma zero_weight_sum_grade_collision_control:
  "pair_weight 1 (-1) (0,0)=pair_weight 1 (-1) (1,1) \<and>
    pair_grade (0,0)=pair_grade (1,1) \<and> (0::nat,0::nat)\<noteq>(1,1)"
  by (simp add: pair_weight_def pair_grade_def)
lemma negative_coordinate_same_face_control:
  "pair_weight 2 (-1) (1,1)=pair_weight 2 (-1) (2,3) \<and>
    pair_grade (1,1)\<noteq>pair_grade (2,3)"
  by (simp add: pair_weight_def pair_grade_def)
lemma zero_face_mass_control:
  "card (biv_support (leading_form rho sigma (0::complex poly_operator)))=weyl_mass (0::complex poly_operator)"
  by (simp add: leading_form_def weyl_mass_def)

section \<open>Leading Mate\<close>

lemma symbol_one_A1:
  "pbw_symbol (id :: 'k::field_char_0 poly_operator) = (1 :: 'k bivariate)"
  using pbw_symbol_normal_monomial[of 0 0, where 'a='k]
  by (simp add: normal_monomial_def biv_monom_def monom_0 one_pCons)

lemma vDeg_one_A1:
  "v_degree rho sigma (id :: 'k::field_char_0 poly_operator)=0"
  using v_degree_normal_monomial[of rho sigma 0 0, where 'a='k]
  by (simp add: normal_monomial_def pair_weight_def)

lemma leading_mate_one:
  "leading_form rho sigma (id :: 'k::field_char_0 poly_operator) = (1 :: 'k bivariate)"
  using leading_normal_monomial[of rho sigma 0 0, where 'a='k]
  by (simp add: normal_monomial_def biv_monom_def monom_0 one_pCons)

lemma leadingPoisson_eq_zero_of_exact_commutator:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and weight: "0<rho+sigma" and exact: "op_comp Q P-op_comp P Q=id"
    and target: "0<v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma)"
  shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0"
proof (rule ccontr)
  assume nonzero: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>0"
  note commutator = leading_form_commutator[OF P Q weight nonzero]
  have "0=v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma)"
    using conjunct1[OF commutator] by (simp only: exact vDeg_one_A1)
  then show False using target by arith
qed

lemma exactPair_leadingPoisson_zero_or_one:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and weight: "0<rho+sigma" and exact: "op_comp Q P-op_comp P Q=id"
  shows "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0 \<or>
    biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
proof (cases "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0")
  case True
  then show ?thesis by simp
next
  case False
  note commutator = leading_form_commutator[OF P Q weight False]
  have "1=biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)"
    using conjunct2[OF commutator] by (simp only: exact leading_mate_one)
  then show ?thesis by simp
qed

lemma exactPair_target_eq_zero_of_leadingPoisson_eq_one:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and weight: "0<rho+sigma" and exact: "op_comp Q P-op_comp P Q=id"
    and bracket: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=1"
  shows "v_degree rho sigma Q+v_degree rho sigma P-(rho+sigma)=0"
proof -
  have nonzero: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)\<noteq>0"
    using bracket by simp
  note commutator = leading_form_commutator[OF P Q weight nonzero]
  show ?thesis using conjunct1[OF commutator] by (simp only: exact vDeg_one_A1; arith)
qed

section \<open>Weyl Grade Convolution\<close>

lemma pbw_product_support_witness:
  assumes mem: "u\<in>biv_support (pbw_product_polynomial S T c d)"
  shows "\<exists>p\<in>S. \<exists>q\<in>T. \<exists>k\<le>min (fst q) (snd p).
    u=(fst p+fst q-k,snd p+snd q-k)"
proof -
  have nz: "(\<Sum>p\<in>S. \<Sum>q\<in>T. \<Sum>k\<le>min (fst q) (snd p).
      biv_coeff (contraction_term c d p q k) (fst u) (snd u)) \<noteq> 0"
    using mem by (simp add: biv_support_def pbw_product_polynomial_def biv_coeff_sum)
  obtain p where p: "p\<in>S" and nzp: "(\<Sum>q\<in>T. \<Sum>k\<le>min (fst q) (snd p).
      biv_coeff (contraction_term c d p q k) (fst u) (snd u)) \<noteq> 0"
    by (rule sum.not_neutral_contains_not_neutral[OF nz])
  obtain q where q: "q\<in>T" and nzq: "(\<Sum>k\<le>min (fst q) (snd p).
      biv_coeff (contraction_term c d p q k) (fst u) (snd u)) \<noteq> 0"
    by (rule sum.not_neutral_contains_not_neutral[OF nzp])
  obtain k where k: "k\<in>{..min (fst q) (snd p)}" and nzk: "biv_coeff (contraction_term c d p q k) (fst u) (snd u)\<noteq>0"
    by (rule sum.not_neutral_contains_not_neutral[OF nzq])
  have ue: "u=(fst p+fst q-k,snd p+snd q-k)"
    using nzk by (auto simp: contraction_term_def prod_eq_iff split: if_splits)
  show ?thesis by (rule bexI[of _ p], rule bexI[of _ q], rule exI[of _ k]) (use p q k ue in auto)
qed
lemma contraction_preserves_grade:
  assumes "k\<le>min (fst q) (snd p)"
  shows "pair_grade (fst p+fst q-k,snd p+snd q-k)=pair_grade p+pair_grade q"
  using normal_contraction_weight[OF assms, of 1 "-1" "fst p" "snd q"]
  by (simp add: pair_weight_def pair_grade_def algebra_simps)
lemma symbol_mul_grade_decomposition:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and u: "u\<in>biv_support (pbw_symbol (op_comp P Q))"
  shows "\<exists>p\<in>biv_support (pbw_symbol P). \<exists>q\<in>biv_support (pbw_symbol Q).
    pair_grade u=pair_grade p+pair_grade q"
proof -
  obtain c where fc: "finite {u. c u\<noteq>0}" and pc: "finite_normal_sum {u. c u\<noteq>0} c=P"
    and sc: "biv_support (pbw_symbol P)={u. c u\<noteq>0}"
    using symbol_support_finite_expansion[OF P] by blast
  obtain d where fd: "finite {u. d u\<noteq>0}" and qc: "finite_normal_sum {u. d u\<noteq>0} d=Q"
    and sd: "biv_support (pbw_symbol Q)={u. d u\<noteq>0}"
    using symbol_support_finite_expansion[OF Q] by blast
  have pq: "pbw_symbol (op_comp P Q)=pbw_product_polynomial {u. c u\<noteq>0} {u. d u\<noteq>0} c d"
    using symbol_composition_finite_coordinates[OF fc fd, of c d] by (simp only: pc qc)
  obtain p q k where p: "p\<in>{u. c u\<noteq>0}" and q: "q\<in>{u. d u\<noteq>0}"
    and k: "k\<le>min (fst q) (snd p)" and ue: "u=(fst p+fst q-k,snd p+snd q-k)"
    using pbw_product_support_witness[OF u[unfolded pq]] by blast
  have grade: "pair_grade u=pair_grade p+pair_grade q"
    unfolding ue by (rule contraction_preserves_grade[OF k])
  show ?thesis unfolding sc sd by (rule bexI[of _ p], rule bexI[of _ q]) (use p q grade in auto)
qed
lemma symbol_mul_grade_le:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pb: "\<And>p. p\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade p\<le>m"
    and qb: "\<And>q. q\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade q\<le>n"
    and u: "u\<in>biv_support (pbw_symbol (op_comp P Q))"
  shows "pair_grade u\<le>m+n"
proof -
  obtain p q where p: "p\<in>biv_support (pbw_symbol P)" and q: "q\<in>biv_support (pbw_symbol Q)"
    and eq: "pair_grade u=pair_grade p+pair_grade q"
    using symbol_mul_grade_decomposition[OF P Q u] by blast
  show ?thesis unfolding eq by (rule add_mono[OF pb[OF p] qb[OF q]])
qed
lemma symbol_mul_top_component:
  assumes P: "P\<in>(weyl_algebra :: 'a::field_char_0 poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and pos: "0<rho+sigma"
    and pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
    and qd: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value n"
  shows "weighted_component rho sigma (m+n) (pbw_symbol (op_comp P Q)) =
    weighted_component rho sigma m (pbw_symbol P)*weighted_component rho sigma n (pbw_symbol Q)"
  by (rule symbol_mul_bound_and_top(2)[OF P Q pos pd qd])
lemma weighted_component_nonzero_of_degree:
  "weighted_degree rho sigma (p::'a::field bivariate)=bot.Value m \<Longrightarrow>
    weighted_component rho sigma m p\<noteq>0"
  by (rule weighted_top_component_nonzero)

section \<open>Weyl Statement Interfaces\<close>

definition max_root_mult :: "'a::field poly \<Rightarrow> nat" where
  "max_root_mult p = Max (insert 0 ((\<lambda>a. count (proots p) a) ` set_mset (proots p)))"
lemma root_count_zero_normalized_order:
  "count (proots p) a = (if p=0 then 0 else order a (p::'a::field poly))"
  by (cases "p=0") simp_all
lemma max_root_mult_zero [simp]: "max_root_mult (0::'a::field poly)=0"
  by (simp add: max_root_mult_def)
lemma max_root_mult_constant [simp]: "max_root_mult [:c::'a::field:]=0"
  by (simp add: max_root_mult_def)
lemma max_root_mult_nonzero_order:
  "p\<noteq>0 \<Longrightarrow> max_root_mult (p::'a::field poly)=Max (insert 0 ((\<lambda>a. order a p) ` {a. poly p a=0}))"
  by (simp add: max_root_mult_def)
lemma max_root_mult_root_bound:
  assumes "p\<noteq>0" "poly p a=0"
  shows "order a (p::'a::field poly)\<le>max_root_mult p"
proof -
  have fin: "finite (insert 0 ((\<lambda>x. count (proots p) x) ` set_mset (proots p)))" by simp
  have root: "a\<in>set_mset (proots p)" using assms by simp
  have b: "count (proots p) a\<le>Max (insert 0 ((\<lambda>x. count (proots p) x) ` set_mset (proots p)))"
    by (rule Max_ge[OF fin]) (use root in auto)
  have eq: "order a p=count (proots p) a" by (rule sym, rule count_proots[OF assms(1)])
  show ?thesis unfolding max_root_mult_def eq by (rule b)
qed
lemma max_root_mult_degree_bound:
  "max_root_mult (p::'a::field poly)\<le>degree p"
proof -
  have cb: "count (proots p) a\<le>degree p" for a
    by (rule order_trans[OF count_le_size size_proots_le])
  show ?thesis unfolding max_root_mult_def by (rule Max.boundedI) (use cb in auto)
qed
lemma max_root_mult_linear [simp]: "max_root_mult [:a::'a::field,1:]=1"
  by (simp add: max_root_mult_def)

definition is_counterexample_pair :: "complex poly_operator \<Rightarrow> complex poly_operator \<Rightarrow> bool" where
  "is_counterexample_pair P Q \<longleftrightarrow> P\<in>weyl_algebra \<and> Q\<in>weyl_algebra \<and>
    op_comp Q P-op_comp P Q=id \<and> op_adjoin {P,Q}\<noteq>weyl_algebra"
definition two_root_total_symbol :: "complex poly_operator \<Rightarrow> bool" where
  "two_root_total_symbol T \<longleftrightarrow> poly_linear T \<and>
    (\<exists>lam alpha beta u v. lam\<noteq>0 \<and> alpha\<noteq>0 \<and> beta\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>u \<and> 1\<le>v \<and>
      leading_form 1 1 T=biv_monom lam 0 0*(biv_monom 1 0 1-biv_monom alpha 1 0)^u*
        (biv_monom 1 0 1-biv_monom beta 1 0)^v)"
definition case_alternative :: "complex poly_operator \<Rightarrow> bool" where
  "case_alternative T \<longleftrightarrow> poly_linear T \<and>
    ((\<exists>rho sigma::int. 0<rho \<and> -rho<sigma \<and> sigma\<le>0 \<and>
      gcd (nat (abs rho)) (nat (abs sigma))=1 \<and> strict_crossing rho sigma T) \<or>
      10\<le>weyl_mass T \<or> two_root_total_symbol T)"
lemma counterexample_pair_carrier:
  "is_counterexample_pair P Q \<Longrightarrow> P\<in>weyl_algebra \<and> Q\<in>weyl_algebra"
  by (simp add: is_counterexample_pair_def)
lemma counterexample_pair_source_formula:
  assumes "P\<in>weyl_algebra" "Q\<in>weyl_algebra"
  shows "is_counterexample_pair P Q \<longleftrightarrow> op_comp Q P-op_comp P Q=id \<and> op_adjoin {P,Q}\<noteq>weyl_algebra"
  using assms by (simp add: is_counterexample_pair_def)
lemma pair_generated_inside_weyl:
  assumes "P\<in>weyl_algebra" "Q\<in>weyl_algebra"
  shows "op_adjoin {P,Q}\<subseteq>weyl_algebra"
  by (rule op_adjoin_least[OF _ weyl_subalgebra]) (use assms in auto)
lemma generators_not_counterexample:
  "\<not>is_counterexample_pair x_op y_op"
  by (simp add: is_counterexample_pair_def weyl_algebra_def)
lemma two_root_total_symbol_source_formula:
  assumes "poly_linear T"
  shows "two_root_total_symbol T \<longleftrightarrow>
    (\<exists>lam alpha beta u v. lam\<noteq>0 \<and> alpha\<noteq>0 \<and> beta\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>u \<and> 1\<le>v \<and>
      leading_form 1 1 T=biv_monom lam 0 0*(biv_monom 1 0 1-biv_monom alpha 1 0)^u*
        (biv_monom 1 0 1-biv_monom beta 1 0)^v)"
  using assms by (simp only: two_root_total_symbol_def simp_thms)
lemma case_alternative_source_formula:
  assumes "poly_linear T"
  shows "case_alternative T \<longleftrightarrow>
    ((\<exists>rho sigma::int. 0<rho \<and> -rho<sigma \<and> sigma\<le>0 \<and>
      gcd (nat (abs rho)) (nat (abs sigma))=1 \<and> strict_crossing rho sigma T) \<or>
      10\<le>weyl_mass T \<or> two_root_total_symbol T)"
  using assms by (simp only: case_alternative_def simp_thms)
lemma statement_operator_domains:
  "two_root_total_symbol T \<Longrightarrow> poly_linear T"
  "case_alternative T \<Longrightarrow> poly_linear T"
  by (simp_all add: two_root_total_symbol_def case_alternative_def)

section \<open>Complex Root Budget\<close>

lemma complex_polynomial_companion_root_budget:
 fixes p::"complex poly"
 assumes bound: "card(set_mset(proots p))\<le>L"
 shows "degree p\<le>L*max_root_mult p"
proof -
 have counts: "count(proots p) a\<le>max_root_mult p" if "a\<in>set_mset(proots p)" for a
   unfolding max_root_mult_def
   by (rule Max_ge) (use that in auto)
 have total: "degree p=(\<Sum>a\<in>set_mset(proots p). count(proots p) a)"
   using size_proots_complex[of p]
   by (simp only: size_multiset_overloaded_def Multiset.size_multiset_def wcount_def; simp)
 have "degree p\<le>(\<Sum>a\<in>set_mset(proots p). max_root_mult p)"
   unfolding total by (rule sum_mono) (use counts in blast)
 also have "...=card(set_mset(proots p))*max_root_mult p" by simp
 also have "...\<le>L*max_root_mult p" by (rule mult_le_mono1[OF bound])
 finally show ?thesis .
qed

lemma native_complex_polynomial_max_root_exists:
 fixes p::"complex poly"
 assumes positive: "0<degree p"
 shows "\<exists>c. poly p c=0 \<and> rootMultiplicity c p=max_root_mult p"
proof -
 let ?R="set_mset(proots p)"
 let ?W="(\<lambda>c. count(proots p)c)`?R"
 have nonzero: "p\<noteq>0" using positive by auto
 have roots: "?R\<noteq>{}"
 proof
   assume empty: "?R={}"
   have proots_empty: "proots p={#}" using empty by simp
   have size: "size(proots p)=degree p" by (rule size_proots_complex)
   have "degree p=0" using size by (simp only: proots_empty size_empty)
   then show False using positive by arith
 qed
 have fin: "finite ?W" by simp
 have weights: "?W\<noteq>{}" using roots by simp
 have member: "Max ?W\<in>?W" by (rule Max_in[OF fin weights])
 obtain c where c: "c\<in>?R" and maximum: "Max ?W=count(proots p)c" using member by auto
 have max: "max_root_mult p=count(proots p)c"
   by (simp add: max_root_mult_def Max_insert[OF fin weights] maximum)
 have root: "poly p c=0" using c nonzero by simp
 show ?thesis using root max by (auto simp: rootMultiplicity_eq_count_proots)
qed

section \<open>Degree Minimal Pair\<close>

text \<open>Degree-minimal counterexample pairs obtained by well-ordering the degree
gcd, without imposing any order or mass bound on the mate.\<close>

definition is_degree_minimal_counterexample_pair ::
  "complex poly_operator \<Rightarrow> complex poly_operator \<Rightarrow> bool" where
  "is_degree_minimal_counterexample_pair P Q \<longleftrightarrow>
    is_counterexample_pair P Q \<and>
    (\<forall>R S. is_counterexample_pair R S \<longrightarrow>
      gcd (total_degree P) (total_degree Q) \<le>
      gcd (total_degree R) (total_degree S))"

lemma exists_degreeMinimalCounterexamplePair:
  assumes pair: "is_counterexample_pair P Q"
  shows "\<exists>R S. is_degree_minimal_counterexample_pair R S"
proof -
  let ?values = "\<lambda>d::nat. \<exists>R S::complex poly_operator.
    is_counterexample_pair R S \<and> d=gcd (total_degree R) (total_degree S)"
  have inhabited: "\<exists>d. ?values d" using pair by blast
  have attained: "?values (Least ?values)" by (rule LeastI_ex[OF inhabited])
  obtain R S where counterexample: "is_counterexample_pair R S"
    and degree: "Least ?values=gcd (total_degree R) (total_degree S)"
    using attained by blast
  have minimal: "gcd (total_degree R) (total_degree S) \<le>
    gcd (total_degree T) (total_degree U)" if other: "is_counterexample_pair T U" for T U
  proof -
    have member: "?values (gcd (total_degree T) (total_degree U))" using other by blast
    have "Least ?values \<le> gcd (total_degree T) (total_degree U)"
      by (rule Least_le[where P="?values", OF member])
    then show ?thesis by (simp only: degree)
  qed
  show ?thesis using counterexample minimal
    unfolding is_degree_minimal_counterexample_pair_def by blast
qed

lemma degreeBound_of_minimalPair_bound:
  assumes minimal_bound: "\<And>P Q. is_degree_minimal_counterexample_pair P Q \<Longrightarrow>
    15<gcd (total_degree P) (total_degree Q)"
    and pair: "is_counterexample_pair P Q"
  shows "15<gcd (total_degree P) (total_degree Q)"
proof -
  obtain R S where minimal: "is_degree_minimal_counterexample_pair R S"
    using exists_degreeMinimalCounterexamplePair[OF pair] by blast
  have lower: "15<gcd (total_degree R) (total_degree S)"
    by (rule minimal_bound[OF minimal])
  have compare: "gcd (total_degree R) (total_degree S) \<le>
      gcd (total_degree P) (total_degree Q)"
    using minimal pair unfolding is_degree_minimal_counterexample_pair_def by blast
  show ?thesis by (rule less_le_trans[OF lower compare])
qed

section \<open>General Root Degree\<close>

lemma degree_le_maxMultiplicity_mul_companionDegree:
 fixes r f::"complex poly" and q::nat
 assumes r: "r\<noteq>0" and f: "f\<noteq>0"
 and roots: "\<And>a. poly r a=0 \<Longrightarrow> poly f a=0"
 and multiplicity: "\<And>a. poly r a=0 \<Longrightarrow> rootMultiplicity a r\<le>q"
 shows "degree r\<le>q*degree f"
proof -
 let ?S="set_mset(proots r)"
 let ?T="set_mset(proots f)"
 have total: "degree r=(\<Sum>a\<in>?S. rootMultiplicity a r)"
   using size_proots_complex[of r]
   by (simp only: size_multiset_overloaded_def Multiset.size_multiset_def wcount_def
       rootMultiplicity_eq_count_proots; simp)
 have sum: "(\<Sum>a\<in>?S. rootMultiplicity a r)\<le>(\<Sum>a\<in>?S. q)"
   by (rule sum_mono) (use multiplicity r in auto)
 have subset: "?S\<subseteq>?T" using roots r f by auto
 have card: "card ?S\<le>card ?T" by (rule card_mono) (simp, rule subset)
 have fcard: "card ?T\<le>degree f"
   by (simp only: set_count_proots[OF f]; rule poly_roots_degree[OF f])
 have size: "card ?S\<le>degree f" by (rule order_trans[OF card fcard])
 have "degree r\<le>card ?S*q" using total sum by simp
 also have "...\<le>degree f*q" by (rule mult_le_mono1[OF size])
 also have "...=q*degree f" by (rule mult.commute)
 finally show ?thesis .
qed

lemma substituted_companion_root_count:
 fixes S r f::"complex poly" and rho::nat
 assumes rho: "0<rho" and S: "S\<noteq>0" and f: "f\<noteq>0"
 and roots: "\<And>a. poly r a=0 \<Longrightarrow> poly f a=0"
 and face: "\<And>z. poly S z=0 \<Longrightarrow> z=0 \<or> poly r (z^rho)=0"
 shows "card(set_mset(proots S))\<le>1+rho*degree f"
proof -
 let ?T="[:0,1:]*pcompose f ([:0,1:]^rho)"
 have powerdegree: "0<degree ([:0,1:]^rho::complex poly)" using rho by (simp add: degree_power_eq)
 have compnz: "pcompose f ([:0,1:]^rho)\<noteq>0" using f
   by (simp only: pcompose_eq_0_iff[OF powerdegree] not_False_eq_True)
 have Tnz: "?T\<noteq>0" using compnz by simp
 have subset: "set_mset(proots S)\<subseteq>set_mset(proots ?T)"
 proof (intro subsetI)
   fix z assume z: "z\<in>set_mset(proots S)"
   have Sz: "poly S z=0" using z S by simp
   have Tz: "poly ?T z=0" using face[OF Sz] roots by (auto simp: poly_pcompose)
   show "z\<in>set_mset(proots ?T)" using Tz Tnz by simp
 qed
 have card: "card(set_mset(proots S))\<le>card(set_mset(proots ?T))"
   by (rule card_mono) (simp, rule subset)
 have rootsbound: "card(set_mset(proots ?T))\<le>degree ?T"
   by (simp only: set_count_proots[OF Tnz]; rule poly_roots_degree[OF Tnz])
 have degree: "degree ?T\<le>1+rho*degree f"
   using degree_mult_le[of "[:0,1:]::complex poly" "pcompose f ([:0,1:]^rho)"]
     degree_pcompose_le[of f "[:0,1:]^rho"]
   by (simp add: degree_power_eq mult.commute; arith)
 show ?thesis by (rule order_trans[OF card order_trans[OF rootsbound degree]])
qed

lemma GenComp_substituted_companion_root_count:
 fixes r f S::"complex poly" and delta H W rho::nat
 assumes h: "GenComp delta H W r f" and delta: "0<delta" and r0: "poly r 0=1" and f: "f\<noteq>0"
 and rho: "0<rho" and S: "S\<noteq>0"
 and face: "\<And>z. poly S z=0 \<Longrightarrow> z=0 \<or> poly r (z^rho)=0"
 shows "card(set_mset(proots S))\<le>1+rho*degree f"
 by (rule substituted_companion_root_count[OF rho S f _ face])
   (rule GenComp_isRoot_f[OF h delta r0], assumption)

lemma GenComp_powered_face_root_count:
 fixes r f S::"complex poly" and delta H W rho b k::nat and nu::complex
 assumes h: "GenComp delta H W r f" and delta: "0<delta" and r0: "poly r 0=1" and f: "f\<noteq>0"
 and rho: "0<rho" and S: "S\<noteq>0"
 and shape: "S=[:nu:]*[:0,1:]^b*(pcompose r ([:0,1:]^rho))^k"
 shows "card(set_mset(proots S))\<le>1+rho*degree f"
proof (rule GenComp_substituted_companion_root_count[OF h delta r0 f rho S])
 fix z assume Sz: "poly S z=0"
 have nuz: "nu\<noteq>0" using S shape by auto
 have eq: "nu*z^b*(poly r (z^rho))^k=0" using Sz by (simp add: shape poly_pcompose)
 show "z=0 \<or> poly r (z^rho)=0" using eq nuz by auto
qed

lemma exists_max_rootMultiplicity:
 fixes r::"complex poly"
 assumes positive: "0<degree r"
 shows "\<exists>a. poly r a=0 \<and> (\<forall>b. poly r b=0 \<longrightarrow> rootMultiplicity b r\<le>rootMultiplicity a r)"
proof -
 have rnz: "r\<noteq>0" using positive by auto
 obtain a where root: "poly r a=0" and max: "rootMultiplicity a r=max_root_mult r"
   using native_complex_polynomial_max_root_exists[OF positive] by blast
 have bound: "rootMultiplicity b r\<le>max_root_mult r" if "poly r b=0" for b
 proof -
   let ?W="insert 0 ((\<lambda>x. count(proots r)x)`set_mset(proots r))"
   have finite_weights: "finite ?W" by simp
   have membership: "b\<in>set_mset(proots r)" using that rnz by simp
   have member_weight: "count(proots r)b\<in>?W" using membership by blast
   have inequality: "count(proots r)b\<le>Max ?W" by (rule Max_ge[OF finite_weights member_weight])
   show ?thesis by (simp only: rootMultiplicity_eq_count_proots max_root_mult_def; rule inequality)
 qed
 show ?thesis
 proof (rule exI[where x=a], intro conjI)
   show "poly r a=0" by (rule root)
   show "\<forall>b. poly r b=0 \<longrightarrow> rootMultiplicity b r\<le>rootMultiplicity a r"
   proof (intro allI impI)
     fix b assume root_b: "poly r b=0"
     show "rootMultiplicity b r\<le>rootMultiplicity a r"
       by (simp only: max; rule bound[OF root_b])
   qed
 qed
qed

lemma GenComp_exists_full_multiplicity_root:
 fixes r f::"complex poly" and delta H W::nat
 assumes h: "GenComp delta H W r f" and delta: "0<delta" and r0: "poly r 0=1"
 and r: "0<degree r" and f: "degree f=1"
 shows "\<exists>a. a\<noteq>0 \<and> poly r a=0 \<and> rootMultiplicity a r=degree r"
proof -
 have rnz: "r\<noteq>0" using r by auto
 have fnz: "f\<noteq>0" using f by auto
 obtain a where a: "poly r a=0" and maximal: "\<forall>b. poly r b=0 \<longrightarrow> rootMultiplicity b r\<le>rootMultiplicity a r"
   using exists_max_rootMultiplicity[OF r] by blast
 have containment: "poly f b=0" if "poly r b=0" for b by (rule GenComp_isRoot_f[OF h delta r0 that])
 have maximum_bound: "rootMultiplicity b r\<le>rootMultiplicity a r" if root_b: "poly r b=0" for b
   using maximal root_b by blast
 have bound: "degree r\<le>rootMultiplicity a r*degree f"
   by (rule degree_le_maxMultiplicity_mul_companionDegree[OF rnz fnz containment maximum_bound])
 have lower: "degree r\<le>rootMultiplicity a r" using bound f by simp
 have upper: "rootMultiplicity a r\<le>degree r"
   by (simp only: rootMultiplicity_eq_order[OF rnz]; rule order_degree[OF rnz])
 have anz: "a\<noteq>0" using a r0 by auto
 have equality: "rootMultiplicity a r=degree r" by (rule order_antisym[OF upper lower])
 show ?thesis by (rule exI[where x=a], intro conjI) (rule anz, rule a, rule equality)
qed

end
