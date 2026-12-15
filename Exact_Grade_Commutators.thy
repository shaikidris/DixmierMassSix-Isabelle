theory Exact_Grade_Commutators
  imports "HOL-Computational_Algebra.Polynomial" Weyl_PBW_Core Bivariate_Weighted_Symbols
    Weyl_Symbol_Contractions "HOL-Library.Poly_Mapping"
begin

text \<open>Finite-difference shift polynomials, grade normal forms, opposite-grade
commutators, exact grade projections via AFP \<^verbatim>\<open>Power_Products.except\<close>, and generator
normalization.\<close>

section \<open>Finite Difference\<close>

text \<open>Discrete finite differences and polynomial shift identities over arbitrary
fields of characteristic zero.\<close>

definition fallingFactorialPoly :: "nat \<Rightarrow> 'a::field poly" where
  "fallingFactorialPoly k = (\<Prod>i<k. [:- of_nat (i + 1),1:])"

lemma fallingFactorialPoly_natDegree:
  "degree (fallingFactorialPoly k :: 'a::field poly) = k"
  unfolding fallingFactorialPoly_def
  by (subst degree_prod_sum_eq) simp_all

lemma fallingFactorialPoly_ne_zero:
  assumes hk: "0 < k"
  shows "(fallingFactorialPoly k :: 'a::field poly) \<noteq> 0"
  using hk fallingFactorialPoly_natDegree[where k=k and 'a='a] by auto

lemma polynomial_shift_difference_eq_one_is_linear:
  fixes F :: "'a::field_char_0 poly"
  assumes hF: "pcompose F [:1,1:] - F = 1"
  shows "F = [:0,1:] + [:poly F 0:]"
proof -
  have step: "poly F (1 + of_nat n) = poly F (of_nat n) + 1" for n :: nat
  proof -
    have "poly (pcompose F [:1,1:] - F) (of_nat n) = poly 1 (of_nat n)"
      using hF by simp
    then have "poly F (1 + of_nat n) - poly F (of_nat n) = 1"
      by (simp add: poly_pcompose add.commute)
    then show ?thesis by (simp add: diff_eq_eq add.commute)
  qed
  have eval_nat: "poly F (of_nat n) = poly F 0 + of_nat n" for n :: nat
    by (induction n) (simp_all add: of_nat_Suc step add_ac)
  let ?D = "F - ([:0,1:] + [:poly F 0:])"
  have subset: "range (of_nat :: nat \<Rightarrow> 'a) \<subseteq> {x. poly ?D x = 0}"
    by (auto simp: eval_nat add.commute)
  have inf: "infinite (range (of_nat :: nat \<Rightarrow> 'a))"
    by (rule range_inj_infinite) (simp add: inj_on_def)
  have "?D = 0"
  proof (rule ccontr)
    assume "?D \<noteq> 0"
    then have "finite {x. poly ?D x = 0}" by (rule poly_roots_finite)
    with subset have "finite (range (of_nat :: nat \<Rightarrow> 'a))"
      by (rule finite_subset)
    with inf show False by contradiction
  qed
  then show ?thesis by simp
qed

lemma natDegree_eq_one_of_shift_difference_eq_one:
  fixes F :: "'a::field_char_0 poly"
  assumes hF: "pcompose F [:1,1:] - F = 1"
  shows "degree F = 1"
  by (subst polynomial_shift_difference_eq_one_is_linear[OF hF]) simp

lemma natDegree_eq_one_of_shift_difference_eq_one_step:
  fixes F :: "'a::field_char_0 poly" and a :: 'a
  assumes ha: "a \<noteq> 0"
    and hF: "pcompose F [:a,1:] - F = 1"
  shows "degree F = 1"
proof -
  let ?G = "pcompose F [:0,a:]"
  have scaled: "pcompose (pcompose F [:a,1:]) [:0,a:] - ?G = 1"
    using arg_cong[OF hF, of "\<lambda>H. pcompose H [:0,a:]"]
    by (simp add: pcompose_diff pcompose_1)
  have inner: "pcompose [:0,a:] [:1,1:] = pcompose [:a,1:] [:0,a:]"
    by (simp add: pcompose_pCons)
  have Gcomp: "pcompose ?G [:1,1:] = pcompose (pcompose F [:a,1:]) [:0,a:]"
    by (simp only: pcompose_assoc[symmetric] inner)
  have "pcompose ?G [:1,1:] - ?G = 1"
    by (simp only: Gcomp scaled)
  then have "degree ?G = 1"
    by (rule natDegree_eq_one_of_shift_difference_eq_one)
  with ha show ?thesis by (simp add: degree_pcompose)
qed

lemma natDegree_eq_one_of_reverse_shift_difference_eq_one_step:
  fixes F :: "'a::field_char_0 poly" and a :: 'a
  assumes ha: "a \<noteq> 0"
    and hF: "F - pcompose F [:a,1:] = 1"
  shows "degree F = 1"
proof -
  have "pcompose (-F) [:a,1:] - (-F) = 1"
    using hF by (simp add: pcompose_uminus)
  from natDegree_eq_one_of_shift_difference_eq_one_step[OF ha this]
  show ?thesis by simp
qed

lemma product_reverse_shift_difference_forces_unit_factor_degree:
  fixes f A g :: "'a::field_char_0 poly" and k :: nat
  assumes hk: "0 < k" and hf: "f \<noteq> 0" and hA: "A \<noteq> 0"
    and hg: "g \<noteq> 0" and hAdeg: "degree A = k"
    and h: "f * A * g - pcompose (f * A * g) [:of_nat k,1:] = 1"
  shows "degree f = 0 \<and> k = 1 \<and> degree g = 0"
proof -
  have step: "(of_nat k :: 'a) \<noteq> 0" using hk by simp
  have "degree (f * A * g) = 1"
    by (rule natDegree_eq_one_of_reverse_shift_difference_eq_one_step[OF step h])
  then have "degree f + k + degree g = 1"
    using hf hA hg by (simp add: degree_mult_eq hAdeg)
  with hk show ?thesis by arith
qed

lemma fallingFactorial_shift_difference_forces_generator_case:
  fixes f g :: "'a::field_char_0 poly" and k :: nat
  assumes hk: "0 < k" and hf: "f \<noteq> 0" and hg: "g \<noteq> 0"
    and h: "f * fallingFactorialPoly k * g -
      pcompose (f * fallingFactorialPoly k * g) [:of_nat k,1:] = 1"
  shows "degree f = 0 \<and> k = 1 \<and> degree g = 0"
  by (rule product_reverse_shift_difference_forces_unit_factor_degree[OF
      hk hf fallingFactorialPoly_ne_zero[OF hk] hg fallingFactorialPoly_natDegree h])

lemma shiftProduct_eq_one_forces_constant_factors:
  fixes f g :: "'a::field_char_0 poly"
  assumes hf: "f \<noteq> 0" and hg: "g \<noteq> 0"
    and h: "pcompose ([:0,1:] * f * pcompose g [:1,1:]) [:1,1:] -
      ([:0,1:] * f * pcompose g [:1,1:]) = 1"
  shows "degree f = 0 \<and> degree g = 0"
proof -
  have deg: "degree ([:0,1:] * f * pcompose g [:1,1:]) = 1"
    by (rule natDegree_eq_one_of_shift_difference_eq_one[OF h])
  have shiftne: "pcompose g [:1,1:] \<noteq> 0"
    using hg by (simp add: pcompose_eq_0_iff)
  have "1 + degree f + degree g = 1"
    using deg hf shiftne by (simp add: degree_mult_eq degree_pcompose)
  then show ?thesis by arith
qed

section \<open>Generator Centralizer\<close>

lemma normal_monomial_comp_y:
  "op_comp (normal_monomial i j) y_op = (normal_monomial i (Suc j) :: 'k::field poly_operator)"
  by (rule ext) (simp add: op_comp_def normal_monomial_apply y_op_def funpow_Suc_right funpow_swap1)

lemma yOp_commutator_normalOrderedMonomial:
  "op_comp y_op (normal_monomial i j) - op_comp (normal_monomial i j) y_op =
    (\<lambda>p. smult (of_nat i) (normal_monomial (i-1) j p))"
  by (simp only: y_normal_monomial normal_monomial_comp_y add_diff_cancel_right')

lemma pbwCoeff_finset_sum:
  fixes F :: "nat \<times> nat \<Rightarrow> 'k::field_char_0 poly_operator"
  assumes "finite S"
  shows "pbw_coeff (\<Sum>u\<in>S. F u) i j = (\<Sum>u\<in>S. pbw_coeff (F u) i j)"
proof -
  have z: "pbw_coeff (0::'k poly_operator) i j=0" by (simp add: pbw_coeff_def)
  show ?thesis using assms
  proof (induction S)
    case empty show ?case by (simp only: sum.empty z)
  next
    case (insert x S)
    show ?case by (simp only: sum.insert[OF insert.hyps] pbw_coeff_add insert.IH)
  qed
qed

lemma centralizer_sum_apply:
  "(\<Sum>u\<in>S. F u) p = (\<Sum>u\<in>S. F u p :: 'k::field poly)"
  by (induction S rule: infinite_finite_induct) auto

lemma centralizer_finite_sum_as_operators:
  "finite_normal_sum S c = (\<Sum>u\<in>S. (\<lambda>p. smult (c u) (normal_monomial (fst u) (snd u) p)))"
  by (rule ext) (simp add: finite_normal_sum_def centralizer_sum_apply)

lemma centralizer_commutator_expansion:
  "op_comp y_op (finite_normal_sum S c) - op_comp (finite_normal_sum S c) y_op =
   (\<Sum>u\<in>S. (\<lambda>p. smult (c u * of_nat (fst u)) (normal_monomial (fst u-1) (snd u) p)))"
proof -
  have mon: "y_op (normal_monomial a b p) - normal_monomial a b (y_op p) =
      smult (of_nat a) (normal_monomial (a-1) b p)" for a b p
    using fun_cong[OF yOp_commutator_normalOrderedMonomial[of a b], of p]
    by (simp only: op_comp_def minus_apply)
  have ds: "pderiv (\<Sum>u\<in>A. f u) = (\<Sum>u\<in>A. pderiv (f u))" for A f
    using higher_pderiv_sum[where n=1 and f=f and A=A] by simp
  show ?thesis
    by (rule ext) (simp add: op_comp_def finite_normal_sum_def y_op_def ds
      pderiv_smult sum_subtractf[symmetric] smult_diff_right[symmetric] mon[unfolded y_op_def] smult_smult centralizer_sum_apply)
qed

lemma yOp_commutator_pbwCoeff:
  fixes R :: "'k::field_char_0 poly_operator"
  assumes hR: "R \<in> weyl_algebra"
  shows "pbw_coeff (op_comp y_op R - op_comp R y_op) i j =
    of_nat (Suc i) * pbw_coeff R (Suc i) j"
proof -
  obtain c where fin: "finite {u. c u \<noteq> 0}" and rep: "finite_normal_sum {u. c u \<noteq> 0} c = R"
    using weyl_exists_finite_coordinates[OF hR] by blast
  let ?S = "{u. c u \<noteq> 0}"
  have coeff: "pbw_coeff R (Suc i) j = c (Suc i,j)"
    unfolding rep[symmetric] by (rule pbw_coeff_finite_coordinates[OF fin])
  have shift: "pbw_coeff (op_comp y_op R-op_comp R y_op) i j =
    (\<Sum>u\<in>?S. c u * of_nat (fst u) * (if i=fst u-1 \<and> j=snd u then 1 else 0))"
    unfolding rep[symmetric] centralizer_commutator_expansion
    by (simp only: pbwCoeff_finset_sum[OF fin] pbw_coeff_smult pbw_coeff_normal_monomial)
  have off: "c u * of_nat (fst u) * (if i=fst u-1 \<and> j=snd u then 1 else 0) = (0::'k)"
    if "u \<noteq> (Suc i,j)" for u
  proof (cases "fst u=0")
    case True then show ?thesis by simp
  next
    case False
    have hnot: "\<not>(i=fst u-1 \<and> j=snd u)" using that False by (cases u) auto
    show ?thesis by (simp only: hnot if_False mult_zero_right)
  qed
  have sum:
    "(\<Sum>u\<in>?S. c u * of_nat (fst u) * (if i=fst u-1 \<and> j=snd u then 1 else 0)) = c (Suc i,j) * of_nat (Suc i)"
  proof (cases "(Suc i,j) \<in> ?S")
    case True
    have delta: "c u * of_nat (fst u) * (if i=fst u-1 \<and> j=snd u then 1 else 0) =
      (if u=(Suc i,j) then c (Suc i,j)*of_nat (Suc i) else 0)" for u
    proof (cases "u=(Suc i,j)")
      case True then show ?thesis by simp
    next
      case False
      show ?thesis using off[OF False] by (simp only: False if_False)
    qed
    show ?thesis using True by (simp only: delta sum.delta[OF fin] True if_True)
  next
    case False
    have z: "c (Suc i,j)=0" using False by simp
    have "(\<Sum>u\<in>?S. c u * of_nat (fst u) * (if i=fst u-1 \<and> j=snd u then 1 else 0)) = 0"
    proof (rule sum.neutral, rule ballI)
      fix u assume hu: "u \<in> ?S"
      have ne: "u \<noteq> (Suc i,j)" using hu False by auto
      show "c u * of_nat (fst u) * (if i=fst u-1 \<and> j=snd u then 1 else 0)=0"
        by (rule off[OF ne])
    qed
    then show ?thesis by (simp add: z)
  qed
  show ?thesis using shift sum by (simp only: coeff mult.commute)
qed

lemma pbwCoeff_pos_x_eq_zero_of_commutes_y:
  fixes R :: "'k::field_char_0 poly_operator"
  assumes "R \<in> weyl_algebra" "op_comp y_op R-op_comp R y_op=0"
  shows "pbw_coeff R (Suc i) j=0"
proof -
  have z: "pbw_coeff (0::'k poly_operator) i j=0" by (simp add: pbw_coeff_def)
  have nz: "(of_nat (Suc i)::'k) \<noteq> 0" by (simp only: of_nat_eq_0_iff)
  have eq: "0=of_nat (Suc i)*pbw_coeff R (Suc i) j"
    using yOp_commutator_pbwCoeff[OF assms(1), of i j]
    by (simp only: assms(2) z)
  from eq nz show ?thesis by (metis mult_eq_0_iff)
qed

lemma mem_adjoin_y_of_commutes_y:
  fixes R :: "'k::field_char_0 poly_operator"
  assumes hR: "R \<in> weyl_algebra" and comm: "op_comp y_op R-op_comp R y_op=0"
  shows "R \<in> op_adjoin {y_op}"
proof -
  obtain c where fin: "finite {u. c u \<noteq> 0}" and rep: "finite_normal_sum {u. c u \<noteq> 0} c = R"
    using weyl_exists_finite_coordinates[OF hR] by blast
  have support: "fst u=0" if "c u \<noteq> 0" for u
  proof (rule ccontr)
    assume nz: "fst u \<noteq> 0"
    obtain i where i: "fst u=Suc i" using nz by (cases "fst u") auto
    have z: "pbw_coeff R (Suc i) (snd u)=0"
      by (rule pbwCoeff_pos_x_eq_zero_of_commutes_y[OF hR comm])
    have "c u=0" using z
      by (simp add: rep[symmetric] pbw_coeff_finite_coordinates[OF fin] i[symmetric])
    with that show False by contradiction
  qed
  have term_mem: "(\<lambda>p. smult (c u) (normal_monomial (fst u) (snd u) p)) \<in> op_adjoin {y_op}"
    if "u\<in>{u. c u \<noteq> 0}" for u
  proof -
    have zero: "fst u=0" using support that by simp
    have y: "y_op \<in> op_adjoin {y_op}" by (rule op_adjoin.generator) simp
    have "(y_op ^^ snd u) \<in> op_adjoin {y_op}" by (rule op_adjoin_power[OF y])
    then show ?thesis using op_adjoin_smult[of "y_op ^^ snd u" "{y_op}" "c u"]
      by (simp add: zero normal_monomial_def op_comp_def)
  qed
  show ?thesis unfolding rep[symmetric] centralizer_finite_sum_as_operators
    by (rule op_adjoin_sum[OF term_mem])
qed

section \<open>Grade Normal Forms\<close>

text \<open>Shifted PBW normal forms for homogeneous components of fixed positive or
negative grade, indexed by finite support.\<close>

primrec lower_shift_poly :: "nat \<Rightarrow> 'k::field poly" where
  "lower_shift_poly 0 = 1"
| "lower_shift_poly (Suc i) = lower_shift_poly i * ([:0,1:] - [:of_nat (Suc i):])"

primrec upper_shift_poly_of :: "nat \<Rightarrow> nat \<Rightarrow> 'k::field poly" where
  "upper_shift_poly_of k 0 = 1"
| "upper_shift_poly_of k (Suc i) = upper_shift_poly_of k i * ([:0,1:] - [:of_nat (Suc (i+k)):])"

lemma euler_shift_pbw:
  "op_comp (euler_yx - op_scalar (of_nat (Suc n))) (normal_monomial n i) =
    (normal_monomial (Suc n) (Suc i) :: 'k::field poly_operator)"
proof -
  have advance: "op_comp euler_yx (normal_monomial n i) =
    (\<lambda>p. smult (of_nat (Suc n)) (normal_monomial n i p)) + normal_monomial (Suc n) (Suc i)"
    unfolding euler_yx_def op_comp_assoc x_normal_monomial
    by (simp only: y_normal_monomial; simp)
  show ?thesis
  proof (rule ext)
    fix p
    have applied: "euler_yx (normal_monomial n i p) =
      smult (of_nat (Suc n)) (normal_monomial n i p) + normal_monomial (Suc n) (Suc i) p"
      using fun_cong[OF advance, of p] by (simp add: op_comp_def)
    show "op_comp (euler_yx - op_scalar (of_nat (Suc n))) (normal_monomial n i) p =
      normal_monomial (Suc n) (Suc i) p"
      by (simp add: op_comp_def op_scalar_def applied)
  qed
qed

lemma eval_shifted_factor:
  "op_poly_eval (euler_yx :: 'k::field poly_operator) ([:0,1:] - [:c:]) = euler_yx - op_scalar c"
  by (simp only: op_poly_eval_diff[OF euler_yx_linear]
    op_poly_eval_X[OF euler_yx_linear] op_poly_eval_const[OF euler_yx_linear])

lemma lower_shift_basis:
  "op_comp (op_poly_eval euler_yx (lower_shift_poly i)) (y_op ^^ k) =
    (normal_monomial i (i+k) :: 'k::field poly_operator)"
proof (induction i)
  case 0
  show ?case
    by (simp add: op_poly_eval_one[OF euler_yx_linear] normal_monomial_def op_comp_def fun_eq_iff)
next
  case (Suc i)
  have reordered: "op_poly_eval euler_yx (lower_shift_poly (Suc i)) =
    op_comp (euler_yx-op_scalar (of_nat (Suc i))) (op_poly_eval euler_yx (lower_shift_poly i))"
    by (simp only: lower_shift_poly.simps(2) mult.commute[of "lower_shift_poly i"]
      op_poly_eval_mult[OF euler_yx_linear] eval_shifted_factor)
  show ?case
    by (simp only: reordered op_comp_assoc Suc.IH euler_shift_pbw; simp add: add_Suc)
qed

lemma upper_shift_of_basis:
  "op_comp (op_poly_eval euler_yx (upper_shift_poly_of k i)) (x_op ^^ k) =
    (normal_monomial (i+k) i :: 'k::field poly_operator)"
proof (induction i)
  case 0
  show ?case
    by (simp add: op_poly_eval_one[OF euler_yx_linear] normal_monomial_def op_comp_def fun_eq_iff)
next
  case (Suc i)
  have reordered: "op_poly_eval euler_yx (upper_shift_poly_of k (Suc i)) =
    op_comp (euler_yx-op_scalar (of_nat (Suc (i+k)))) (op_poly_eval euler_yx (upper_shift_poly_of k i))"
    by (simp only: upper_shift_poly_of.simps(2) mult.commute[of "upper_shift_poly_of k i"]
      op_poly_eval_mult[OF euler_yx_linear] eval_shifted_factor)
  show ?case
    by (simp only: reordered op_comp_assoc Suc.IH euler_shift_pbw; simp add: add_Suc)
qed

lemma op_poly_eval_sum:
  assumes "poly_linear S" "finite I"
  shows "op_poly_eval S (\<Sum>i\<in>I. f i) = (\<Sum>i\<in>I. op_poly_eval S (f i))"
  using assms(2) by (induction I)
    (simp_all add: op_poly_eval_add[OF assms(1)])

lemma grade_operator_sum_apply:
  assumes "finite I"
  shows "(\<Sum>i\<in>I. F i) p = (\<Sum>i\<in>I. F i p)"
  using assms by (induction I) simp_all

lemma grade_neg_representation:
  fixes T :: "'k::field_char_0 poly_operator"
  assumes T: "T \<in> weyl_algebra"
    and grade: "\<And>u. u \<in> biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u = -int k"
  shows "\<exists>f::'k poly. T = op_comp (op_poly_eval euler_yx f) (y_op ^^ k)"
proof -
  obtain c where finite: "finite {u. c u \<noteq> 0}"
    and reconstruct: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    and support: "biv_support (pbw_symbol T) = {u. c u \<noteq> 0}"
    using symbol_support_finite_expansion[OF T] by blast
  let ?I = "{u. c u \<noteq> 0}"
  let ?f = "\<Sum>u\<in>?I. smult (c u) (lower_shift_poly (fst u))"
  have indices: "snd u = fst u + k" if "u \<in> ?I" for u
    using grade[of u] that support by (simp add: pair_grade_def; presburger)
  have terms: "smult (c u) (op_poly_eval euler_yx (lower_shift_poly (fst u)) ((y_op ^^ k) p)) =
    smult (c u) (normal_monomial (fst u) (snd u) p)" if "u \<in> ?I" for u p
    using fun_cong[OF lower_shift_basis[of "fst u" k, where 'k='k], of p] indices[OF that]
    by (simp only: op_comp_def indices[OF that])
  have equality: "op_comp (op_poly_eval euler_yx ?f) (y_op ^^ k) = finite_normal_sum ?I c"
    by (rule ext) (simp only: op_poly_eval_sum[OF euler_yx_linear finite]
      op_poly_eval_smult[OF euler_yx_linear] op_comp_def finite_normal_sum_def grade_operator_sum_apply[OF finite];
      rule sum.cong[OF refl]; use terms in auto)
  show ?thesis by (rule exI[of _ ?f]) (use equality reconstruct in simp)
qed

lemma grade_nat_representation:
  fixes T :: "'k::field_char_0 poly_operator"
  assumes T: "T \<in> weyl_algebra"
    and grade: "\<And>u. u \<in> biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u = int k"
  shows "\<exists>f::'k poly. T = op_comp (op_poly_eval euler_yx f) (x_op ^^ k)"
proof -
  obtain c where finite: "finite {u. c u \<noteq> 0}"
    and reconstruct: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    and support: "biv_support (pbw_symbol T) = {u. c u \<noteq> 0}"
    using symbol_support_finite_expansion[OF T] by blast
  let ?I = "{u. c u \<noteq> 0}"
  let ?f = "\<Sum>u\<in>?I. smult (c u) (upper_shift_poly_of k (snd u))"
  have indices: "fst u = snd u + k" if "u \<in> ?I" for u
    using grade[of u] that support by (simp add: pair_grade_def; presburger)
  have terms: "smult (c u) (op_poly_eval euler_yx (upper_shift_poly_of k (snd u)) ((x_op ^^ k) p)) =
    smult (c u) (normal_monomial (fst u) (snd u) p)" if "u \<in> ?I" for u p
    using fun_cong[OF upper_shift_of_basis[of k "snd u", where 'k='k], of p] indices[OF that]
    by (simp only: op_comp_def indices[OF that])
  have equality: "op_comp (op_poly_eval euler_yx ?f) (x_op ^^ k) = finite_normal_sum ?I c"
    by (rule ext) (simp only: op_poly_eval_sum[OF euler_yx_linear finite]
      op_poly_eval_smult[OF euler_yx_linear] op_comp_def finite_normal_sum_def grade_operator_sum_apply[OF finite];
      rule sum.cong[OF refl]; use terms in auto)
  show ?thesis by (rule exI[of _ ?f]) (use equality reconstruct in simp)
qed

lemma grade_minus_one_representation:
  fixes T :: "'k::field_char_0 poly_operator"
  assumes "T \<in> weyl_algebra"
    "\<And>u. u \<in> biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u = -1"
  shows "\<exists>f::'k poly. T = op_comp (op_poly_eval euler_yx f) y_op"
  using grade_neg_representation[OF assms(1), where k=1] assms(2) by simp

lemma grade_plus_one_representation:
  fixes T :: "'k::field_char_0 poly_operator"
  assumes "T \<in> weyl_algebra"
    "\<And>u. u \<in> biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u = 1"
  shows "\<exists>f::'k poly. T = op_comp (op_poly_eval euler_yx f) x_op"
  using grade_nat_representation[OF assms(1), where k=1] assms(2) by simp

section \<open>Opposite Grade Commutator\<close>

text \<open>Opposite-grade commutator identities for exact pairs \<open>Q P - P Q = id\<close>, using
Euler shifts, falling and rising factorials, and scalar finite differences.\<close>

definition rising_factorial_poly :: "nat \<Rightarrow> 'k::field poly" where
  "rising_factorial_poly k = (\<Prod>i<k. [:of_nat i,1:])"

lemma rising_factorial_poly_succ:
  "rising_factorial_poly (Suc k) = [:of_nat k,1:] * (rising_factorial_poly k :: 'k::field poly)"
  by (simp add: rising_factorial_poly_def mult.commute)

lemma falling_factorial_poly_succ:
  "fallingFactorialPoly (Suc k) = [:-of_nat (Suc k),1:] * (fallingFactorialPoly k :: 'k::field poly)"
  by (simp add: fallingFactorialPoly_def mult.commute)

lemma falling_comp_add_eq_rising:
  "pcompose (fallingFactorialPoly k) [:of_nat k,1:] = (rising_factorial_poly k :: 'k::field poly)"
proof -
  let ?r = "\<lambda>i. k-Suc i"
  have reflected: "?r ` {..<k} = {..<k}"
  proof (rule set_eqI)
    fix i
    show "i \<in> ?r ` {..<k} \<longleftrightarrow> i \<in> {..<k}"
    proof
      assume "i \<in> ?r ` {..<k}"
      then obtain j where "j<k" "i=k-Suc j" by auto
      then show "i \<in> {..<k}" by (simp; arith)
    next
      assume "i \<in> {..<k}"
      then have i_less: "i<k" by simp
      have less: "k-Suc i<k" using i_less by arith
      have inverse: "k-Suc (k-Suc i)=i" using i_less by arith
      show "i \<in> ?r ` {..<k}" by (rule image_eqI[of _ _ "k-Suc i"]) (simp_all add: inverse less)
    qed
  qed
  have injective: "inj_on ?r {..<k}"
    by (rule inj_onI) (simp; arith)
  have factor: "pcompose [:-of_nat (i+1),1:] [:of_nat k,1:] = ([:of_nat (k-Suc i),1:]::'k poly)"
    if "i<k" for i
  proof -
    have le: "Suc i \<le> k" using that by arith
    have cast: "(of_nat (k-Suc i)::'k) = of_nat k-of_nat (Suc i)"
      by (rule of_nat_diff[OF le])
    show ?thesis by (simp add: pcompose_pCons cast)
  qed
  have "pcompose (fallingFactorialPoly k) [:of_nat k,1:] = (\<Prod>i<k. [:of_nat (?r i),1:]::'k poly)"
    unfolding fallingFactorialPoly_def pcompose_prod
    by (rule prod.cong[OF refl]) (rule factor; simp)
  also have "... = (\<Prod>i<k. [:of_nat i,1:]::'k poly)"
    using prod.reindex[OF injective, of "\<lambda>i. [:of_nat i,1:]::'k poly"] reflected
    by (simp add: comp_def)
  finally show ?thesis unfolding rising_factorial_poly_def .
qed

lemma operator_scalar_power_intertwining:
  fixes S u :: "'k::field poly_operator"
  assumes linear: "poly_linear u"
    and relation: "op_comp u S = op_comp (S+op_scalar c) u"
  shows "(u ^^ k) (S v) = S ((u ^^ k) v) + smult (of_nat k*c) ((u ^^ k) v)"
proof -
  have base: "u (S w) = S (u w)+smult c (u w)" for w
    using fun_cong[OF relation, of w] by (simp add: op_comp_def op_scalar_def)
  show ?thesis
    by (induction k)
      (use linear in \<open>auto simp: funpow.simps(2) o_def poly_linear_def base
        smult_add_left smult_smult algebra_simps\<close>)
qed

lemma ypow_yx_shift_map:
  "op_comp (y_op ^^ k) euler_yx =
    op_comp (euler_yx+op_scalar (of_nat k)) (y_op ^^ k :: 'k::field poly_operator)"
proof -
  have relation: "op_comp y_op euler_yx = op_comp (euler_yx+op_scalar 1) y_op"
    by (rule ext) (simp add: euler_yx_def op_comp_def x_op_def y_op_def
      op_scalar_def pderiv_mult pderiv_add pderiv_pCons algebra_simps)
  show ?thesis by (rule ext)
    (simp only: op_comp_def plus_fun_def op_scalar_def;
      use operator_scalar_power_intertwining[OF poly_linear_y relation, of k] in auto)
qed

lemma xpow_yx_shift_map:
  "op_comp (x_op ^^ k) euler_yx =
    op_comp (euler_yx-op_scalar (of_nat k)) (x_op ^^ k :: 'k::field poly_operator)"
proof -
  have relation: "op_comp x_op euler_yx = op_comp (euler_yx+op_scalar (-1)) x_op"
    by (rule ext) (simp add: euler_yx_def op_comp_def x_op_def y_op_def
      op_scalar_def pderiv_mult pderiv_pCons algebra_simps)
  show ?thesis by (rule ext)
    (simp only: op_comp_def minus_apply op_scalar_def;
      use operator_scalar_power_intertwining[OF poly_linear_x relation, of k] in auto)
qed

lemma eval_comp_add_nat:
  "op_poly_eval (euler_yx :: 'k::field poly_operator) (pcompose p [:of_nat k,1:]) =
    op_poly_eval (euler_yx+op_scalar (of_nat k)) p"
proof -
  have affine:
    "op_poly_eval (euler_yx :: 'k poly_operator) [:of_nat k,1:] = euler_yx+op_scalar (of_nat k)"
    by (rule ext) (simp add: op_poly_eval_pCons[OF euler_yx_linear]
      op_comp_def op_scalar_def poly_linear_zero_image[OF euler_yx_linear] add.commute)
  show ?thesis by (simp only: op_poly_eval_pcompose[OF euler_yx_linear] affine)
qed

lemma eval_comp_sub_nat:
  "op_poly_eval (euler_yx :: 'k::field poly_operator) (pcompose p [:-of_nat k,1:]) =
    op_poly_eval (euler_yx-op_scalar (of_nat k)) p"
proof -
  have affine:
    "op_poly_eval (euler_yx :: 'k poly_operator) [:-of_nat k,1:] = euler_yx-op_scalar (of_nat k)"
    by (rule ext) (simp add: op_poly_eval_pCons[OF euler_yx_linear]
      op_comp_def op_scalar_def poly_linear_zero_image[OF euler_yx_linear] smult_minus_left)
  show ?thesis by (simp only: op_poly_eval_pcompose[OF euler_yx_linear] affine)
qed

lemma ypow_aeval_yx_shift:
  "op_comp (y_op ^^ k) (op_poly_eval euler_yx p) =
    op_comp (op_poly_eval euler_yx (pcompose p [:of_nat k,1:])) (y_op ^^ k :: 'k::field poly_operator)"
proof -
  have linear: "poly_linear (y_op ^^ k :: 'k poly_operator)" by (rule poly_linear_power) simp
  show ?thesis
    using polynomial_aeval_intertwining[OF euler_yx_linear linear poly_linear_scalar ypow_yx_shift_map, of p]
    by (simp only: eval_comp_add_nat)
qed

lemma xpow_aeval_yx_shift:
  "op_comp (x_op ^^ k) (op_poly_eval euler_yx p) =
    op_comp (op_poly_eval euler_yx (pcompose p [:-of_nat k,1:])) (x_op ^^ k :: 'k::field poly_operator)"
proof -
  have linear: "poly_linear (x_op ^^ k :: 'k poly_operator)" by (rule poly_linear_power) simp
  have signed: "euler_yx+op_scalar (-of_nat k)=(euler_yx-op_scalar (of_nat k) :: 'k poly_operator)"
    by (rule ext) (simp add: op_scalar_def smult_minus_left)
  have relation:
    "op_comp (x_op ^^ k) euler_yx = op_comp (euler_yx+op_scalar (-of_nat k)) (x_op ^^ k :: 'k poly_operator)"
    by (simp only: signed xpow_yx_shift_map)
  show ?thesis
    using polynomial_aeval_intertwining[OF euler_yx_linear linear poly_linear_scalar relation, of p]
    by (simp only: signed eval_comp_sub_nat)
qed

lemma xpow_ypow_eq_falling:
  "op_comp (x_op ^^ k) (y_op ^^ k) = op_poly_eval euler_yx (fallingFactorialPoly k :: 'k::field poly)"
proof -
  have polynomial: "lower_shift_poly k = (fallingFactorialPoly k :: 'k poly)"
    by (induction k) (simp_all add: fallingFactorialPoly_def mult.commute)
  have basis:
    "op_poly_eval euler_yx (lower_shift_poly k) = (normal_monomial k k :: 'k poly_operator)"
    using lower_shift_basis[of k 0, where 'k='k] by simp
  show ?thesis using basis polynomial by (simp only: normal_monomial_def)
qed

lemma ypow_xpow_eq_rising:
  "op_comp (y_op ^^ k) (x_op ^^ k) = op_poly_eval euler_yx (rising_factorial_poly k :: 'k::field poly)"
proof (induction k)
  case 0
  show ?case
    by (simp add: rising_factorial_poly_def op_poly_eval_one[OF euler_yx_linear] op_comp_def
        fun_eq_iff)
next
  case (Suc k)
  have split: "op_comp (y_op ^^ Suc k) (x_op ^^ Suc k) =
    op_comp (op_comp (y_op ^^ k) euler_yx) (x_op ^^ k :: 'k poly_operator)"
    by (rule ext)
       (simp add: euler_yx_def op_comp_def funpow_Suc_right funpow.simps(2) o_def funpow_swap1)
  have "op_comp (y_op ^^ Suc k) (x_op ^^ Suc k) =
    op_comp (euler_yx+op_scalar (of_nat k)) (op_comp (y_op ^^ k) (x_op ^^ k :: 'k poly_operator))"
    by (simp only: split ypow_yx_shift_map op_comp_assoc)
  also have "... = op_comp (op_poly_eval euler_yx [:of_nat k,1:]) (op_poly_eval euler_yx (rising_factorial_poly k))"
    by (simp only: Suc.IH op_poly_eval_pCons[OF euler_yx_linear]
        op_poly_eval_const[OF euler_yx_linear];
      simp add: op_comp_def op_scalar_def fun_eq_iff add.commute poly_linear_zero_image[OF euler_yx_linear])
  also have "... = op_poly_eval euler_yx (rising_factorial_poly (Suc k))"
    by (simp only: op_poly_eval_mult[OF euler_yx_linear, symmetric] rising_factorial_poly_succ)
  finally show ?case .
qed

lemma opposite_grade_normal_form_commutator:
  fixes f g :: "'k::field poly"
  shows "op_comp (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) -
    op_comp (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) =
    op_poly_eval euler_yx (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k -
      f*pcompose g [:of_nat k,1:]*rising_factorial_poly k)"
proof -
  have QP: "op_comp (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) =
    op_poly_eval euler_yx (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k)"
  proof -
    have "op_comp (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) =
      op_comp (op_comp (op_poly_eval euler_yx g) (op_comp (x_op ^^ k) (op_poly_eval euler_yx f))) (y_op ^^ k)"
      by (simp only: op_comp_assoc)
    also have "... = op_comp (op_comp (op_poly_eval euler_yx g)
      (op_comp (op_poly_eval euler_yx (pcompose f [:-of_nat k,1:])) (x_op ^^ k))) (y_op ^^ k)"
      by (simp only: xpow_aeval_yx_shift)
    also have "... = op_comp (op_comp (op_poly_eval euler_yx g)
      (op_poly_eval euler_yx (pcompose f [:-of_nat k,1:]))) (op_comp (x_op ^^ k) (y_op ^^ k))"
      by (simp only: op_comp_assoc)
    also have "... = op_poly_eval euler_yx (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k)"
      by (simp only: xpow_ypow_eq_falling op_poly_eval_mult[OF euler_yx_linear])
    finally show ?thesis .
  qed
  have PQ: "op_comp (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) =
    op_poly_eval euler_yx (f*pcompose g [:of_nat k,1:]*rising_factorial_poly k)"
  proof -
    have "op_comp (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) =
      op_comp (op_comp (op_poly_eval euler_yx f) (op_comp (y_op ^^ k) (op_poly_eval euler_yx g))) (x_op ^^ k)"
      by (simp only: op_comp_assoc)
    also have "... = op_comp (op_comp (op_poly_eval euler_yx f)
      (op_comp (op_poly_eval euler_yx (pcompose g [:of_nat k,1:])) (y_op ^^ k))) (x_op ^^ k)"
      by (simp only: ypow_aeval_yx_shift)
    also have "... = op_comp (op_comp (op_poly_eval euler_yx f)
      (op_poly_eval euler_yx (pcompose g [:of_nat k,1:]))) (op_comp (y_op ^^ k) (x_op ^^ k))"
      by (simp only: op_comp_assoc)
    also have "... = op_poly_eval euler_yx (f*pcompose g [:of_nat k,1:]*rising_factorial_poly k)"
      by (simp only: ypow_xpow_eq_rising op_poly_eval_mult[OF euler_yx_linear])
    finally show ?thesis .
  qed
  show ?thesis by (simp only: QP PQ op_poly_eval_diff[OF euler_yx_linear])
qed

lemma falling_product_comp_add:
  "pcompose (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k) [:of_nat k,1:] =
    (f*pcompose g [:of_nat k,1:]*rising_factorial_poly k :: 'k::field poly)"
  by (simp add: pcompose_mult pcompose_assoc[symmetric] falling_comp_add_eq_rising
    pcompose_pCons mult_ac)

lemma opposite_grade_normal_forms_commutator_eq_scalar:
  fixes f g :: "'k::field_char_0 poly"
  assumes exact: "op_comp (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) -
    op_comp (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) = id"
  shows "g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k -
    pcompose (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k) [:of_nat k,1:] = 1"
proof -
  have evaluated: "op_poly_eval euler_yx (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k -
    pcompose (g*pcompose f [:-of_nat k,1:]*fallingFactorialPoly k) [:of_nat k,1:]) = op_poly_eval euler_yx 1"
    using exact opposite_grade_normal_form_commutator[where f=f and g=g and k=k]
    by (simp only: falling_product_comp_add op_poly_eval_one[OF euler_yx_linear])
  show ?thesis by (rule injD[OF aeval_yx_injective evaluated])
qed

lemma opposite_grade_exact_pair_forces_generator_forms:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra" and positive: "0<k"
    and Pgrade: "\<And>u. u \<in> biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u = -int k"
    and Qgrade: "\<And>u. u \<in> biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u = int k"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "\<exists>f g::'k poly. P=op_comp (op_poly_eval euler_yx f) (y_op ^^ k) \<and>
    Q=op_comp (op_poly_eval euler_yx g) (x_op ^^ k) \<and> k=1 \<and> degree f=0 \<and> degree g=0"
proof -
  obtain f where Pf: "P=op_comp (op_poly_eval euler_yx f) (y_op ^^ k)"
    using grade_neg_representation[OF P Pgrade] by blast
  obtain g where Qg: "Q=op_comp (op_poly_eval euler_yx g) (x_op ^^ k)"
    using grade_nat_representation[OF Q Qgrade] by blast
  have normal_exact: "op_comp (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) -
    op_comp (op_comp (op_poly_eval euler_yx f) (y_op ^^ k)) (op_comp (op_poly_eval euler_yx g) (x_op ^^ k)) = id"
    using exact by (simp only: Pf Qg)
  have difference: "g*fallingFactorialPoly k*pcompose f [:-of_nat k,1:] -
    pcompose (g*fallingFactorialPoly k*pcompose f [:-of_nat k,1:]) [:of_nat k,1:] = 1"
    using opposite_grade_normal_forms_commutator_eq_scalar[OF normal_exact] by (simp add: mult_ac)
  have gn: "g \<noteq> 0" and fn: "pcompose f [:-of_nat k,1:] \<noteq> 0"
    using difference by auto
  have rigid: "degree g=0 \<and> k=1 \<and> degree (pcompose f [:-of_nat k,1:])=0"
    by (rule fallingFactorial_shift_difference_forces_generator_case[OF positive gn fn difference])
  have fdegree: "degree f=0" using rigid by (simp add: degree_pcompose)
  show ?thesis by (rule exI[of _ f], rule exI[of _ g]) (use Pf Qg rigid fdegree in auto)
qed

section \<open>Exact Grade Projection\<close>

lemma symbol_mul_grade_eq:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and pg: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u=g"
    and qg: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u=h"
  shows "u\<in>biv_support (pbw_symbol (op_comp P Q)) \<Longrightarrow> pair_grade u=g+h"
proof -
  assume u: "u\<in>biv_support (pbw_symbol (op_comp P Q))"
  obtain p q where p: "p\<in>biv_support (pbw_symbol P)" and q: "q\<in>biv_support (pbw_symbol Q)"
    and eq: "pair_grade u=pair_grade p+pair_grade q"
    using symbol_mul_grade_decomposition[OF P Q u] by blast
  show ?thesis using eq pg[OF p] qg[OF q] by simp
qed

lemma symbol_sub_grade_eq:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and pg: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u=g"
    and qg: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u=g"
  shows "u\<in>biv_support (pbw_symbol (P-Q)) \<Longrightarrow> pair_grade u=g"
proof -
  assume u: "u\<in>biv_support (pbw_symbol (P-Q))"
  have diff: "P-Q\<in>weyl_algebra"
    using P Q unfolding weyl_algebra_def by (rule op_adjoin.diff)
  have nz: "pbw_coeff P (fst u) (snd u)-pbw_coeff Q (fst u) (snd u)\<noteq>0"
    using u by (simp add: weyl_symbol_support[OF diff] pbw_pair_support_def pbw_coeff_diff)
  have "u\<in>biv_support (pbw_symbol P) \<or> u\<in>biv_support (pbw_symbol Q)"
    using nz
      by (auto simp: weyl_symbol_support[OF P] weyl_symbol_support[OF Q] pbw_pair_support_def)
  then show ?thesis using pg qg by blast
qed

definition grade_filtered_coeffs :: "(nat\<times>nat,complex) poly_mapping \<Rightarrow> int \<Rightarrow> (nat\<times>nat,complex) poly_mapping" where
  "grade_filtered_coeffs c g = Power_Products.except c {u. pair_grade u \<noteq> g}"

lemma grade_filtered_coeffs_lookup:
  "Poly_Mapping.lookup (grade_filtered_coeffs c g) u =
    (if pair_grade u=g then Poly_Mapping.lookup c u else 0)"
  by (simp add: grade_filtered_coeffs_def Power_Products.lookup_except)

definition grade_filtered_sum :: "(nat\<times>nat,complex) poly_mapping \<Rightarrow> int \<Rightarrow> complex poly_operator" where
  "grade_filtered_sum c g = finite_normal_sum (Poly_Mapping.keys (grade_filtered_coeffs c g))
    (Poly_Mapping.lookup (grade_filtered_coeffs c g))"
lemma grade_filtered_sum_mem:
  "grade_filtered_sum c g\<in>weyl_algebra"
  unfolding grade_filtered_sum_def by (rule finite_normal_sum_in_weyl) simp

definition grade_filtered_element :: "(nat\<times>nat,complex) poly_mapping \<Rightarrow> int \<Rightarrow> complex poly_operator" where
  "grade_filtered_element c g = grade_filtered_sum c g"
lemma grade_filtered_element_mem:
  "grade_filtered_element c g\<in>weyl_algebra"
  unfolding grade_filtered_element_def by (rule grade_filtered_sum_mem)
lemma grade_filtered_element_coeff:
  "pbw_coeff (grade_filtered_element c g) i j =
    (if int i-int j=g then Poly_Mapping.lookup c (i,j) else 0)"
  unfolding grade_filtered_element_def grade_filtered_sum_def
  by (simp add: pbw_coeff_finite_normal_sum Poly_Mapping.in_keys_iff grade_filtered_coeffs_lookup
      pair_grade_def)
lemma grade_filtered_element_has_grade:
  "u\<in>biv_support (pbw_symbol (grade_filtered_element c g)) \<Longrightarrow> pair_grade u=g"
  by (auto simp: weyl_symbol_support[OF grade_filtered_element_mem] pbw_pair_support_def
      grade_filtered_element_coeff pair_grade_def split: if_splits)

lemma exists_exact_grade_projection:
  fixes T :: "complex poly_operator"
  assumes T: "T\<in>weyl_algebra"
  shows "\<exists>S\<in>weyl_algebra.
    (\<forall>u\<in>biv_support (pbw_symbol S). pair_grade u=g) \<and>
    (\<forall>i j. pbw_coeff S i j=(if int i-int j=g then pbw_coeff T i j else 0))"
  by (rule bexI[of _ "grade_filtered_element (biv_sparse (pbw_symbol T)) g"])
    (auto simp: grade_filtered_element_coeff lookup_biv_sparse weyl_symbol_coeff[OF T]
      intro: grade_filtered_element_has_grade grade_filtered_element_mem)

lemma grade_projection_remainder_le:
  fixes T S :: "complex poly_operator"
  assumes T: "T\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
    and upper: "\<And>u. u\<in>biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u\<le>g"
    and coeff: "\<And>i j. pbw_coeff S i j=(if int i-int j=g then pbw_coeff T i j else 0)"
  shows "u\<in>biv_support (pbw_symbol (T-S)) \<Longrightarrow> pair_grade u\<le>g-1"
proof -
  assume u: "u\<in>biv_support (pbw_symbol (T-S))"
  have diff: "T-S\<in>weyl_algebra"
    using T S unfolding weyl_algebra_def by (rule op_adjoin.diff)
  have nz: "pbw_coeff T (fst u) (snd u)-pbw_coeff S (fst u) (snd u)\<noteq>0"
    using u by (simp add: weyl_symbol_support[OF diff] pbw_pair_support_def pbw_coeff_diff)
  have ne: "pair_grade u\<noteq>g" and tnz: "pbw_coeff T (fst u) (snd u)\<noteq>0"
    using nz by (auto simp: coeff pair_grade_def split: if_splits)
  have mem: "u\<in>biv_support (pbw_symbol T)"
    using tnz by (simp add: weyl_symbol_support[OF T] pbw_pair_support_def)
  show ?thesis using upper[OF mem] ne by linarith
qed

section \<open>GGV Grade Normalization\<close>

text \<open>Scalar normalization and generated-algebra invariance for exact pairs.\<close>

lemma adjoin_eq_top_of_xy_mem:
  fixes S :: "'k::field poly_operator set"
  assumes "S \<subseteq> weyl_algebra" "op_subalgebra S"
    "x_op \<in> S" "y_op \<in> S"
  shows "S = weyl_algebra"
  using assms weyl_least by blast

definition pbw_constant :: "complex poly_operator \<Rightarrow> complex" where
  "pbw_constant T = biv_coeff (pbw_symbol T) 0 0"

definition remove_pbw_constant :: "complex poly_operator \<Rightarrow> complex poly_operator" where
  "remove_pbw_constant T = T - op_scalar (pbw_constant T)"

lemma grade_scalar_carrier:
  "op_scalar c \<in> (weyl_algebra :: 'k::field poly_operator set)"
  unfolding weyl_algebra_def by (rule op_adjoin.scalar)

lemma remove_pbw_constant_carrier:
  "T \<in> weyl_algebra \<Longrightarrow> remove_pbw_constant T \<in> weyl_algebra"
  unfolding remove_pbw_constant_def weyl_algebra_def
  by (rule op_adjoin.diff) (auto intro: op_adjoin.scalar)

lemma grade_symbol_scalar:
  "pbw_symbol (op_scalar c :: 'k::field_char_0 poly_operator) = biv_monom c 0 0"
proof -
  have ident: "pbw_symbol (id :: 'k poly_operator) = biv_monom 1 0 0"
    using pbw_symbol_normal_monomial[of 0 0, where 'a='k]
    by (simp add: normal_monomial_def)
  have "pbw_symbol (op_scalar c :: 'k poly_operator) = smult [:c:] (pbw_symbol id)"
    using weyl_symbol_smult[where T="id :: 'k poly_operator" and c=c]
    by (simp add: weyl_algebra_def op_scalar_def)
  also have "... = biv_monom c 0 0"
    by (simp add: ident biv_monom_def monom_0)
  finally show ?thesis .
qed

lemma symbol_remove_pbw_constant:
  assumes "T \<in> weyl_algebra"
  shows "pbw_symbol (remove_pbw_constant T) =
    pbw_symbol T - biv_monom (pbw_constant T) 0 0"
  unfolding remove_pbw_constant_def
  by (simp only: weyl_symbol_sub[OF assms grade_scalar_carrier] grade_symbol_scalar)

lemma remove_pbw_constant_scalar_free:
  assumes "T \<in> weyl_algebra"
  shows "(0,0) \<notin> biv_support (pbw_symbol (remove_pbw_constant T))"
  by (simp add: symbol_remove_pbw_constant[OF assms] biv_support_def pbw_constant_def)

lemma remove_pbw_constant_coeff_of_ne_zero:
  assumes "T \<in> weyl_algebra" "(i,j) \<noteq> (0,0)"
  shows "biv_coeff (pbw_symbol (remove_pbw_constant T)) i j =
    biv_coeff (pbw_symbol T) i j"
  using assms(2) by (auto simp: symbol_remove_pbw_constant[OF assms(1)])

lemma remove_pbw_constant_support_iff:
  assumes "T \<in> weyl_algebra" "u \<noteq> (0,0)"
  shows "u \<in> biv_support (pbw_symbol (remove_pbw_constant T)) \<longleftrightarrow>
    u \<in> biv_support (pbw_symbol T)"
  using remove_pbw_constant_coeff_of_ne_zero[OF assms(1), of "fst u" "snd u"] assms(2)
  by (simp add: biv_support_def)

lemma remove_pbw_constant_preserves_nonpositive_grades:
  assumes T: "T \<in> weyl_algebra"
    and side: "\<And>u. u \<in> biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u \<le> 0"
    and mem: "u \<in> biv_support (pbw_symbol (remove_pbw_constant T))"
  shows "pair_grade u \<le> 0"
proof -
  have nz: "u \<noteq> (0,0)" using mem remove_pbw_constant_scalar_free[OF T] by blast
  have "u \<in> biv_support (pbw_symbol T)"
    using mem remove_pbw_constant_support_iff[OF T nz] by simp
  then show ?thesis by (rule side)
qed

lemma grade_linear_subtract:
  assumes "poly_linear T"
  shows "T (p - q) = T p - T q"
proof -
  have neg: "T (-q) = - T q"
    proof -
    have "T (smult (-1) q) = smult (-1) (T q)"
      using assms unfolding poly_linear_def by blast
    then show ?thesis by (simp only: smult_minus_left smult_1_left)
  qed
  show ?thesis using assms neg unfolding poly_linear_def
    by (metis diff_conv_add_uminus)
qed

lemma grade_linear_smult:
  "poly_linear T \<Longrightarrow> T (smult c p) = smult c (T p)"
  by (simp add: poly_linear_def)

lemma remove_pbw_constant_exact_pair:
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and exact: "op_comp Q P - op_comp P Q = id"
  shows "op_comp (remove_pbw_constant Q) (remove_pbw_constant P) -
    op_comp (remove_pbw_constant P) (remove_pbw_constant Q) = id"
proof -
  have pl: "poly_linear P" and ql: "poly_linear Q"
    using P Q by (auto intro: weyl_linear)
  have eq: "op_comp (remove_pbw_constant Q) (remove_pbw_constant P) -
      op_comp (remove_pbw_constant P) (remove_pbw_constant Q) = op_comp Q P - op_comp P Q"
    by (rule ext) (use pl ql in \<open>auto simp: remove_pbw_constant_def op_comp_def
      op_scalar_def grade_linear_subtract[OF pl] grade_linear_subtract[OF ql]
      grade_linear_smult[OF pl] grade_linear_smult[OF ql] smult_diff_right smult_smult algebra_simps\<close>)
  show ?thesis using eq exact by simp
qed

lemma generation_of_remove_pbw_constant_generation:
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and gen: "op_adjoin {remove_pbw_constant P,remove_pbw_constant Q} = weyl_algebra"
  shows "op_adjoin {P,Q} = weyl_algebra"
proof -
  have norm: "remove_pbw_constant T \<in> op_adjoin {P,Q}" if "T \<in> {P,Q}" for T
    unfolding remove_pbw_constant_def
    by (rule op_adjoin.diff) (use that in \<open>auto intro: op_adjoin.generator op_adjoin.scalar\<close>)
  have lower: "op_adjoin {remove_pbw_constant P,remove_pbw_constant Q} \<subseteq> op_adjoin {P,Q}"
    by (rule op_adjoin_least) (use norm P Q in \<open>auto intro: op_adjoin_subalgebra weyl_linear\<close>)
  have upper: "op_adjoin {P,Q} \<subseteq> weyl_algebra"
    by (rule weyl_nested_adjoin) (use P Q in auto)
  show ?thesis using lower upper gen by blast
qed

lemma scalar_free_operator_without_nonconstant_is_zero:
  fixes T :: "complex poly_operator"
  assumes T: "T \<in> weyl_algebra"
    and scalar: "(0,0) \<notin> biv_support (pbw_symbol T)"
    and empty: "\<not>(\<exists>u\<in>biv_support (pbw_symbol T). u \<noteq> (0,0))"
  shows "T = 0"
proof -
  have coeff: "biv_coeff (pbw_symbol T) i j = 0" for i j
    using scalar empty by (auto simp: biv_support_def)
  have sym: "pbw_symbol T = 0" by (rule biv_eqI) (simp add: coeff)
  have zero: "(0 :: complex poly_operator) \<in> weyl_algebra"
    by (simp add: weyl_algebra_def)
  show ?thesis by (rule weyl_symbol_injective[OF T zero]) (simp add: sym)
qed

lemma scalar_free_exact_pair_left_nonconstant:
  fixes P Q :: "complex poly_operator"
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and exact: "op_comp Q P - op_comp P Q = id"
    and scalar: "(0,0) \<notin> biv_support (pbw_symbol P)"
  shows "\<exists>u\<in>biv_support (pbw_symbol P). u \<noteq> (0,0)"
proof (rule ccontr)
  assume empty: "\<not>(\<exists>u\<in>biv_support (pbw_symbol P). u \<noteq> (0,0))"
  have Pzero: "P = 0" by (rule scalar_free_operator_without_nonconstant_is_zero[OF P scalar empty])
  have "(0 :: complex poly) = 1"
    using fun_cong[OF exact, of 1] poly_linear_zero_image[OF weyl_linear[OF Q]]
    by (simp add: Pzero op_comp_def)
  then show False by simp
qed

lemma scalar_free_exact_pair_right_nonconstant:
  fixes P Q :: "complex poly_operator"
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and exact: "op_comp Q P - op_comp P Q = id"
    and scalar: "(0,0) \<notin> biv_support (pbw_symbol Q)"
  shows "\<exists>u\<in>biv_support (pbw_symbol Q). u \<noteq> (0,0)"
proof (rule ccontr)
  assume empty: "\<not>(\<exists>u\<in>biv_support (pbw_symbol Q). u \<noteq> (0,0))"
  have Qzero: "Q = 0" by (rule scalar_free_operator_without_nonconstant_is_zero[OF Q scalar empty])
  have "(0 :: complex poly) = 1"
    using fun_cong[OF exact, of 1] poly_linear_zero_image[OF weyl_linear[OF P]]
    by (simp add: Qzero op_comp_def)
  then show False by simp
qed

section \<open>Grade Projection Adapters\<close>

lemma symbol_exact_grade_projection:
 fixes T :: "complex poly_operator"
 assumes T: "T\<in>weyl_algebra"
 shows "\<exists>S\<in>weyl_algebra.
   (\<forall>d\<in>biv_support (pbw_symbol S). pair_grade d=g) \<and>
   pbw_symbol S=weighted_component 1 (-1) g (pbw_symbol T)"
proof -
 obtain S where S: "S\<in>weyl_algebra"
   and grade: "\<forall>d\<in>biv_support (pbw_symbol S). pair_grade d=g"
   and coeff: "\<forall>i j. pbw_coeff S i j=(if int i-int j=g then pbw_coeff T i j else 0)"
   using exists_exact_grade_projection[OF T, where g=g] by blast
 have symbol: "pbw_symbol S=weighted_component 1 (-1) g (pbw_symbol T)"
 proof (rule biv_eqI)
  fix i j
  show "biv_coeff (pbw_symbol S) i j=biv_coeff (weighted_component 1 (-1) g (pbw_symbol T)) i j"
   using coeff[rule_format, of i j]
   by (simp add: weyl_symbol_coeff[OF S] weyl_symbol_coeff[OF T] weighted_component_coeff
       pair_weight_def)
 qed
 show ?thesis using S grade symbol by blast
qed

lemma exists_nonzero_exact_grade_projection:
 fixes T :: "complex poly_operator"
 assumes T: "T\<in>weyl_algebra"
   and inhabited: "\<exists>d\<in>biv_support (pbw_symbol T). pair_grade d=g"
 shows "\<exists>S\<in>weyl_algebra. S\<noteq>0 \<and>
   (\<forall>d\<in>biv_support (pbw_symbol S). pair_grade d=g) \<and>
   (\<forall>i j. pbw_coeff S i j=(if int i-int j=g then pbw_coeff T i j else 0))"
proof -
 obtain S where S: "S\<in>weyl_algebra"
   and grade: "\<forall>d\<in>biv_support (pbw_symbol S). pair_grade d=g"
   and coeff: "\<forall>i j. pbw_coeff S i j=(if int i-int j=g then pbw_coeff T i j else 0)"
   using exists_exact_grade_projection[OF T, where g=g] by blast
 obtain d where d: "d\<in>biv_support (pbw_symbol T)" and dg: "pair_grade d=g"
   using inhabited by blast
 have tnz: "pbw_coeff T (fst d) (snd d)\<noteq>0"
   using d by (simp add: weyl_symbol_support[OF T] pbw_pair_support_def)
 have snz: "pbw_coeff S (fst d) (snd d)\<noteq>0"
   using coeff[rule_format, of "fst d" "snd d"] tnz dg
   by (simp add: pair_grade_def)
 have nonzero: "S\<noteq>0" using snz by (auto simp: pbw_coeff_def coeff_poly_def)
 show ?thesis using S nonzero grade coeff by blast
qed

section \<open>Opposite Grade Projection\<close>

lemma opposite_weyl_comp:
  "T\<in>weyl_algebra \<Longrightarrow> U\<in>weyl_algebra \<Longrightarrow> op_comp T U\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.comp)
lemma opposite_weyl_diff:
  "T\<in>weyl_algebra \<Longrightarrow> U\<in>weyl_algebra \<Longrightarrow> T-U\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.diff)
lemma avoided_grade_coeff_zero:
  fixes T :: "complex poly_operator"
  assumes T: "T\<in>weyl_algebra"
    and avoid: "\<And>u. u\<in>biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u\<noteq>g"
    and ij: "int i-int j=g"
  shows "pbw_coeff T i j=0"
proof (rule ccontr)
  assume nz: "pbw_coeff T i j\<noteq>0"
  have mem: "(i,j)\<in>biv_support (pbw_symbol T)"
    using nz by (simp add: weyl_symbol_support[OF T] pbw_pair_support_def)
  show False using avoid[OF mem] ij by (simp add: pair_grade_def)
qed
lemma product_avoids_zero_grade:
  fixes L R :: "complex poly_operator"
  assumes L: "L\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
    and separated: "\<And>p q. p\<in>biv_support (pbw_symbol L) \<Longrightarrow>
      q\<in>biv_support (pbw_symbol R) \<Longrightarrow> pair_grade p+pair_grade q\<noteq>0"
  shows "u\<in>biv_support (pbw_symbol (op_comp L R)) \<Longrightarrow> pair_grade u\<noteq>0"
proof -
  assume u: "u\<in>biv_support (pbw_symbol (op_comp L R))"
  obtain p q where p: "p\<in>biv_support (pbw_symbol L)" and q: "q\<in>biv_support (pbw_symbol R)"
    and eq: "pair_grade u=pair_grade p+pair_grade q"
    using symbol_mul_grade_decomposition[OF L R u] by blast
  show ?thesis using separated[OF p q] eq by simp
qed
lemma difference_avoids_grade:
  fixes L R :: "complex poly_operator"
  assumes L: "L\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
    and la: "\<And>u. u\<in>biv_support (pbw_symbol L) \<Longrightarrow> pair_grade u\<noteq>g"
    and ra: "\<And>u. u\<in>biv_support (pbw_symbol R) \<Longrightarrow> pair_grade u\<noteq>g"
  shows "u\<in>biv_support (pbw_symbol (L-R)) \<Longrightarrow> pair_grade u\<noteq>g"
proof -
  assume u: "u\<in>biv_support (pbw_symbol (L-R))"
  show "pair_grade u\<noteq>g"
  proof
    assume eq: "pair_grade u=g"
    have ij: "int (fst u)-int (snd u)=g" using eq by (simp add: pair_grade_def)
    have zL: "pbw_coeff L (fst u) (snd u)=0" by (rule avoided_grade_coeff_zero[OF L la ij])
    have zR: "pbw_coeff R (fst u) (snd u)=0" by (rule avoided_grade_coeff_zero[OF R ra ij])
    show False using u zL zR
      by (simp add: weyl_symbol_support[OF opposite_weyl_diff[OF L R]] pbw_pair_support_def
          pbw_coeff_diff)
  qed
qed
lemma identity_pbw_coeff:
  "pbw_coeff (id :: complex poly_operator) i j=(if i=0 \<and> j=0 then 1 else 0)"
  using pbw_coeff_normal_monomial[of 0 0 i j, where 'a=complex]
  by (simp add: normal_monomial_def)

lemma opposite_grade_projection_is_exact_mate:
  fixes P Q :: "complex poly_operator" and k :: nat
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and pg: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u=-(int k)"
    and comm: "op_comp Q P-op_comp P Q=id"
  shows "\<exists>S\<in>weyl_algebra.
    (\<forall>u\<in>biv_support (pbw_symbol S). pair_grade u=int k) \<and>
    (\<forall>i j. pbw_coeff S i j=(if int i-int j=int k then pbw_coeff Q i j else 0)) \<and>
    op_comp S P-op_comp P S=id \<and>
    op_comp (Q-S) P-op_comp P (Q-S)=0"
proof -
  obtain S where S: "S\<in>weyl_algebra"
    and sg: "\<And>u. u\<in>biv_support (pbw_symbol S) \<Longrightarrow> pair_grade u=int k"
    and sc: "\<And>i j. pbw_coeff S i j=(if int i-int j=int k then pbw_coeff Q i j else 0)"
    using exists_exact_grade_projection[OF Q, of "int k"] by blast
  let ?R="Q-S"
  let ?A="op_comp S P-op_comp P S"
  let ?B="op_comp ?R P-op_comp P ?R"
  have R: "?R\<in>weyl_algebra" by (rule opposite_weyl_diff[OF Q S])
  have A: "?A\<in>weyl_algebra" and B: "?B\<in>weyl_algebra"
    by (intro opposite_weyl_diff opposite_weyl_comp P Q S R)+
  have ra: "pair_grade u\<noteq>int k" if "u\<in>biv_support (pbw_symbol ?R)" for u
    using that by (auto simp: weyl_symbol_support[OF R] pbw_pair_support_def
      pbw_coeff_diff sc pair_grade_def split: if_splits)
  have rp: "pair_grade u\<noteq>0" if "u\<in>biv_support (pbw_symbol (op_comp ?R P))" for u
  proof (rule product_avoids_zero_grade[OF R P _ that])
    fix p q assume p: "p\<in>biv_support (pbw_symbol ?R)" and q: "q\<in>biv_support (pbw_symbol P)"
    show "pair_grade p+pair_grade q\<noteq>0" using ra[OF p] pg[OF q] by linarith
  qed
  have pr: "pair_grade u\<noteq>0" if "u\<in>biv_support (pbw_symbol (op_comp P ?R))" for u
  proof (rule product_avoids_zero_grade[OF P R _ that])
    fix p q assume p: "p\<in>biv_support (pbw_symbol P)" and q: "q\<in>biv_support (pbw_symbol ?R)"
    show "pair_grade p+pair_grade q\<noteq>0" using pg[OF p] ra[OF q] by linarith
  qed
  have ba: "pair_grade u\<noteq>0" if "u\<in>biv_support (pbw_symbol ?B)" for u
    by (rule difference_avoids_grade[OF opposite_weyl_comp[OF R P] opposite_weyl_comp[OF P R] rp pr that])
  have sp: "pair_grade u=0" if "u\<in>biv_support (pbw_symbol (op_comp S P))" for u
    using symbol_mul_grade_eq[OF S P sg pg that] by simp
  have ps: "pair_grade u=0" if "u\<in>biv_support (pbw_symbol (op_comp P S))" for u
    using symbol_mul_grade_eq[OF P S pg sg that] by simp
  have ag: "pair_grade u=0" if "u\<in>biv_support (pbw_symbol ?A)" for u
    by (rule symbol_sub_grade_eq[OF opposite_weyl_comp[OF S P] opposite_weyl_comp[OF P S] sp ps that])
  have splitQ: "Q=S+?R" by simp
  have expanded: "op_comp Q P-op_comp P Q=?A+?B"
    by (subst (1 2) splitQ; simp only: op_comp_add_left op_comp_add_right[OF weyl_linear[OF P]];
        simp add: algebra_simps)
  have sumone: "?A+?B=id" using comm expanded by simp
  have coeff: "pbw_coeff ?A i j=pbw_coeff (id :: complex poly_operator) i j" for i j
  proof (cases "int i-int j=0")
    case True
    have bz: "pbw_coeff ?B i j=0" by (rule avoided_grade_coeff_zero[OF B ba True])
    have eq: "pbw_coeff (?A+?B) i j=pbw_coeff (id :: complex poly_operator) i j"
      using sumone by simp
    show ?thesis using eq bz by (simp only: pbw_coeff_add add_0_right)
  next
    case False
    have az: "pbw_coeff ?A i j=0"
    proof (rule ccontr)
      assume nz: "pbw_coeff ?A i j\<noteq>0"
      have mem: "(i,j)\<in>biv_support (pbw_symbol ?A)" using nz
        by (simp add: weyl_symbol_support[OF A] pbw_pair_support_def)
      show False using ag[OF mem] False by (simp add: pair_grade_def)
    qed
    show ?thesis using False by (auto simp: az identity_pbw_coeff)
  qed
  have aid: "?A=id" by (rule weyl_pbw_injective[OF A _ coeff]) (simp add: weyl_algebra_def)
  have bz: "?B=0" using sumone aid by simp
  show ?thesis by (rule bexI[of _ S]) (use S sg sc aid bz in auto)
qed

section \<open>Opposite Grade Generation\<close>

text \<open>Opposite-grade slices and pure-grade generation over the complex field,
without support, order, degree, or mass restrictions on the mate.\<close>

lemma opposite_grade_homogeneous_pair_reduction:
  fixes P Q :: "complex poly_operator"
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and positive: "0<k"
    and grade: "\<And>u. u \<in> biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u = -int k"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "\<exists>S\<in>weyl_algebra. \<exists>f g::complex poly.
    P=op_comp (op_poly_eval euler_yx f) (y_op ^^ k) \<and>
    S=op_comp (op_poly_eval euler_yx g) (x_op ^^ k) \<and>
    k=1 \<and> degree f=0 \<and> degree g=0 \<and>
    op_comp (Q-S) P-op_comp P (Q-S)=0"
proof -
  obtain S where S: "S \<in> weyl_algebra"
    and sg: "\<And>u. u \<in> biv_support (pbw_symbol S) \<Longrightarrow> pair_grade u=int k"
    and top_exact: "op_comp S P-op_comp P S=id"
    and tail: "op_comp (Q-S) P-op_comp P (Q-S)=0"
    using opposite_grade_projection_is_exact_mate[OF P Q grade exact] by blast
  obtain f g where Pf: "P=op_comp (op_poly_eval euler_yx f) (y_op ^^ k)"
    and Sg: "S=op_comp (op_poly_eval euler_yx g) (x_op ^^ k)"
    and k_one: "k=1" and f_degree: "degree f=0" and g_degree: "degree g=0"
    using opposite_grade_exact_pair_forces_generator_forms[OF P S positive grade sg top_exact]
      by blast
  show ?thesis by (rule bexI[of _ S], rule exI[of _ f], rule exI[of _ g])
    (use S Pf Sg k_one f_degree g_degree tail in auto)
qed

lemma grade_generation_identity_nonzero:
  "(id :: complex poly_operator) \<noteq> 0"
proof
  assume equal: "(id :: complex poly_operator)=0"
  have "(1::complex poly)=0" using fun_cong[OF equal, of 1] by simp
  then show False by simp
qed

lemma grade_generation_constant_polynomial:
  "degree f=0 \<Longrightarrow> f=[:coeff f 0:]"
  for f :: "'k::field poly"
  by (metis degree_eq_zeroE coeff_pCons_0)

lemma opposite_grade_generator_slice:
  fixes P Q :: "complex poly_operator"
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and positive: "0<k"
    and grade: "\<And>u. u \<in> biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u = -int k"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "\<exists>S\<in>weyl_algebra. \<exists>a b::complex.
    P=(\<lambda>p. smult a (y_op p)) \<and>
    S=(\<lambda>p. smult b (x_op p)) \<and>
    op_comp S P-op_comp P S=id \<and> k=1 \<and> a\<noteq>0 \<and>
    op_comp (Q-S) y_op-op_comp y_op (Q-S)=0"
proof -
  obtain S where S: "S \<in> weyl_algebra"
    and sg: "\<And>u. u \<in> biv_support (pbw_symbol S) \<Longrightarrow> pair_grade u=int k"
    and top_exact: "op_comp S P-op_comp P S=id"
    and tail: "op_comp (Q-S) P-op_comp P (Q-S)=0"
    using opposite_grade_projection_is_exact_mate[OF P Q grade exact] by blast
  obtain f g where Pf: "P=op_comp (op_poly_eval euler_yx f) (y_op ^^ k)"
    and Sg: "S=op_comp (op_poly_eval euler_yx g) (x_op ^^ k)"
    and k_one: "k=1" and f_degree: "degree f=0" and g_degree: "degree g=0"
    using opposite_grade_exact_pair_forces_generator_forms[OF P S positive grade sg top_exact]
      by blast
  let ?a = "coeff f 0"
  let ?b = "coeff g 0"
  have eval_f: "op_poly_eval euler_yx f=op_scalar ?a"
    using arg_cong[OF grade_generation_constant_polynomial[OF f_degree], of "op_poly_eval euler_yx"]
    by (simp only: op_poly_eval_const[OF euler_yx_linear])
  have eval_g: "op_poly_eval euler_yx g=op_scalar ?b"
    using arg_cong[OF grade_generation_constant_polynomial[OF g_degree], of "op_poly_eval euler_yx"]
    by (simp only: op_poly_eval_const[OF euler_yx_linear])
  have P_scalar: "P=(\<lambda>p. smult ?a (y_op p))"
    using Pf by (simp add: eval_f k_one op_comp_def op_scalar_def)
  have S_scalar: "S=(\<lambda>p. smult ?b (x_op p))"
    using Sg by (simp add: eval_g k_one op_comp_def op_scalar_def)
  have a_nonzero: "?a\<noteq>0"
  proof
    assume zero: "?a=0"
    have P_zero: "P=0" using P_scalar zero by (simp add: fun_eq_iff)
    have "(id::complex poly_operator)=0"
      using exact poly_linear_zero_image[OF weyl_linear[OF Q]]
      by (simp add: P_zero op_comp_def fun_eq_iff)
    then show False using grade_generation_identity_nonzero by contradiction
  qed
  have tail_carrier: "Q-S \<in> weyl_algebra" by (rule opposite_weyl_diff[OF Q S])
  have tail_linear: "poly_linear (Q-S)" by (rule weyl_linear[OF tail_carrier])
  have tail_y: "op_comp (Q-S) y_op-op_comp y_op (Q-S)=0"
  proof (rule ext)
    fix p
    have scaled: "smult ?a ((Q-S) (y_op p)-y_op ((Q-S) p))=0"
      using fun_cong[OF tail, of p] tail_linear
      by (simp add: P_scalar op_comp_def poly_linear_def smult_diff_right)
    have "(Q-S) (y_op p)-y_op ((Q-S) p)=0"
      using scaled a_nonzero by simp
    then show "(op_comp (Q-S) y_op-op_comp y_op (Q-S)) p=0 p"
      by (simp add: op_comp_def)
  qed
  show ?thesis by (rule bexI[of _ S], rule exI[of _ ?a], rule exI[of _ ?b])
    (use S P_scalar S_scalar top_exact k_one a_nonzero tail_y in auto)
qed

lemma pure_negative_grade_exact_pair_generates:
  fixes P Q :: "complex poly_operator"
  assumes P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and positive: "0<k"
    and grade: "\<And>u. u \<in> biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u = -int k"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "op_adjoin {P,Q}=weyl_algebra"
proof -
  obtain S a b where S: "S \<in> weyl_algebra"
    and P_scalar: "P=(\<lambda>p. smult a (y_op p))"
    and S_scalar: "S=(\<lambda>p. smult b (x_op p))"
    and top_exact: "op_comp S P-op_comp P S=id"
    and a_nonzero: "a\<noteq>0"
    and tail_y: "op_comp (Q-S) y_op-op_comp y_op (Q-S)=0"
    using opposite_grade_generator_slice[OF P Q positive grade exact] by blast
  let ?A = "op_adjoin {P,Q}"
  have P_mem: "P \<in> ?A" and Q_mem: "Q \<in> ?A"
    by (auto intro: op_adjoin.generator)
  have b_nonzero: "b\<noteq>0"
  proof
    assume zero: "b=0"
    have S_zero: "S=0" using S_scalar zero by (simp add: fun_eq_iff)
    have "(id::complex poly_operator)=0"
      using top_exact poly_linear_zero_image[OF weyl_linear[OF P]]
      by (simp add: S_zero op_comp_def fun_eq_iff)
    then show False using grade_generation_identity_nonzero by contradiction
  qed
  have y_mem: "y_op \<in> ?A"
  proof -
    have scaled: "(\<lambda>p. smult (inverse a) (P p)) \<in> ?A"
      by (rule op_adjoin_smult[OF P_mem])
    have unscale: "(\<lambda>p. smult (inverse a) (P p))=y_op"
      by (rule ext) (simp add: P_scalar smult_smult a_nonzero)
    show ?thesis using scaled unscale by simp
  qed
  have tail_carrier: "Q-S \<in> weyl_algebra" by (rule opposite_weyl_diff[OF Q S])
  have centralizer_orientation: "op_comp y_op (Q-S)-op_comp (Q-S) y_op=0"
    using tail_y by simp
  have tail_small: "Q-S \<in> op_adjoin {y_op}"
    by (rule mem_adjoin_y_of_commutes_y[OF tail_carrier centralizer_orientation])
  have closed: "op_subalgebra ?A"
    by (rule op_adjoin_subalgebra) (use P Q in \<open>auto intro: weyl_linear\<close>)
  have small_inside: "op_adjoin {y_op} \<subseteq> ?A"
    by (rule op_adjoin_least[OF _ closed]) (use y_mem in auto)
  have tail_mem: "Q-S \<in> ?A" using small_inside tail_small by blast
  have S_mem: "S \<in> ?A"
  proof -
    have "Q-(Q-S) \<in> ?A" by (rule op_adjoin.diff[OF Q_mem tail_mem])
    then show ?thesis by simp
  qed
  have x_mem: "x_op \<in> ?A"
  proof -
    have scaled: "(\<lambda>p. smult (inverse b) (S p)) \<in> ?A"
      by (rule op_adjoin_smult[OF S_mem])
    have unscale: "(\<lambda>p. smult (inverse b) (S p))=x_op"
      by (rule ext) (simp add: S_scalar smult_smult b_nonzero)
    show ?thesis using scaled unscale by simp
  qed
  have inside: "?A \<subseteq> weyl_algebra"
    by (rule weyl_nested_adjoin) (use P Q in auto)
  show ?thesis by (rule adjoin_eq_top_of_xy_mem[OF inside closed x_mem y_mem])
qed

section \<open>Top Grade Commutator Coefficients\<close>

text \<open>Top-grade commutator coefficient comparison along PBW grade slices. The general
comparison uses \<open>[Q, P]\<close>; the adjacent-grade specialization swaps arguments to
match the \<open>[P, Q] = 1\<close> orientation.\<close>

lemma top_grade_pbw_coeff_zero_of_upper:
  fixes T :: "complex poly_operator"
  assumes T: "T\<in>weyl_algebra"
    and upper: "\<And>u. u\<in>biv_support (pbw_symbol T) \<Longrightarrow> pair_grade u\<le>b"
    and greater: "b<int i-int j"
  shows "pbw_coeff T i j=0"
proof (rule ccontr)
  assume nz: "pbw_coeff T i j\<noteq>0"
  have mem: "(i,j)\<in>biv_support (pbw_symbol T)"
    using nz by (simp add: weyl_symbol_support[OF T] pbw_pair_support_def)
  show False using upper[OF mem] greater by (simp add: pair_grade_def)
qed

lemma top_grade_product_coeff_zero:
  fixes L R :: "complex poly_operator"
  assumes L: "L\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
    and left: "\<And>u. u\<in>biv_support (pbw_symbol L) \<Longrightarrow> pair_grade u\<le>a"
    and right: "\<And>u. u\<in>biv_support (pbw_symbol R) \<Longrightarrow> pair_grade u\<le>b"
    and greater: "a+b<int i-int j"
  shows "pbw_coeff (op_comp L R) i j=0"
  by (rule top_grade_pbw_coeff_zero_of_upper[OF opposite_weyl_comp[OF L R]
      symbol_mul_grade_le[OF L R left right] greater])

lemma top_grade_commutator_coeff_eq:
  fixes P Q Ptop Qtop :: "complex poly_operator" and m n :: int
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and Ptop: "Ptop\<in>weyl_algebra" and Qtop: "Qtop\<in>weyl_algebra"
    and Pupper: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u\<le>m"
    and Qupper: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u\<le>n"
    and Pgrade: "\<And>u. u\<in>biv_support (pbw_symbol Ptop) \<Longrightarrow> pair_grade u=m"
    and Qgrade: "\<And>u. u\<in>biv_support (pbw_symbol Qtop) \<Longrightarrow> pair_grade u=n"
    and Pcoeff: "\<And>a b. pbw_coeff Ptop a b=(if int a-int b=m then pbw_coeff P a b else 0)"
    and Qcoeff: "\<And>a b. pbw_coeff Qtop a b=(if int a-int b=n then pbw_coeff Q a b else 0)"
    and ij: "int i-int j=m+n"
  shows "pbw_coeff (op_comp Q P-op_comp P Q) i j=
    pbw_coeff (op_comp Qtop Ptop-op_comp Ptop Qtop) i j"
proof -
  let ?Plo = "P-Ptop"
  let ?Qlo = "Q-Qtop"
  have Plo: "?Plo\<in>weyl_algebra" by (rule opposite_weyl_diff[OF P Ptop])
  have Qlo: "?Qlo\<in>weyl_algebra" by (rule opposite_weyl_diff[OF Q Qtop])
  have Plo_upper: "pair_grade u\<le>m-1" if "u\<in>biv_support (pbw_symbol ?Plo)" for u
    by (rule grade_projection_remainder_le[OF P Ptop Pupper Pcoeff that])
  have Qlo_upper: "pair_grade u\<le>n-1" if "u\<in>biv_support (pbw_symbol ?Qlo)" for u
    by (rule grade_projection_remainder_le[OF Q Qtop Qupper Qcoeff that])
  have Ptop_upper: "pair_grade u\<le>m" if "u\<in>biv_support (pbw_symbol Ptop)" for u
    using Pgrade[OF that] by simp
  have Qtop_upper: "pair_grade u\<le>n" if "u\<in>biv_support (pbw_symbol Qtop)" for u
    using Qgrade[OF that] by simp
  have gap1: "n-1+m<int i-int j" using ij by linarith
  have gap2: "n+(m-1)<int i-int j" using ij by linarith
  have gap3: "m-1+n<int i-int j" using ij by linarith
  have gap4: "m+(n-1)<int i-int j" using ij by linarith
  have zero_QloP: "pbw_coeff (op_comp ?Qlo P) i j=0"
    by (rule top_grade_product_coeff_zero[OF Qlo P Qlo_upper Pupper gap1])
  have zero_QtopPlo: "pbw_coeff (op_comp Qtop ?Plo) i j=0"
    by (rule top_grade_product_coeff_zero[OF Qtop Plo Qtop_upper Plo_upper gap2])
  have zero_PloQ: "pbw_coeff (op_comp ?Plo Q) i j=0"
    by (rule top_grade_product_coeff_zero[OF Plo Q Plo_upper Qupper gap3])
  have zero_PtopQlo: "pbw_coeff (op_comp Ptop ?Qlo) i j=0"
    by (rule top_grade_product_coeff_zero[OF Ptop Qlo Ptop_upper Qlo_upper gap4])
  have Psplit: "P=Ptop+?Plo" and Qsplit: "Q=Qtop+?Qlo" by simp_all
  have QtopP: "op_comp Qtop P=op_comp Qtop Ptop+op_comp Qtop ?Plo"
    by (subst Psplit, rule op_comp_add_right[OF weyl_linear[OF Qtop]])
  have PtopQ: "op_comp Ptop Q=op_comp Ptop Qtop+op_comp Ptop ?Qlo"
    by (subst Qsplit, rule op_comp_add_right[OF weyl_linear[OF Ptop]])
  have QP: "op_comp Q P=(op_comp Qtop Ptop+op_comp Qtop ?Plo)+op_comp ?Qlo P"
    by (subst Qsplit, simp only: op_comp_add_left QtopP)
  have PQ: "op_comp P Q=(op_comp Ptop Qtop+op_comp Ptop ?Qlo)+op_comp ?Plo Q"
    by (subst Psplit, simp only: op_comp_add_left PtopQ)
  have expanded: "op_comp Q P-op_comp P Q=
    (op_comp Qtop Ptop-op_comp Ptop Qtop)+
    (op_comp ?Qlo P+op_comp Qtop ?Plo-op_comp ?Plo Q-op_comp Ptop ?Qlo)"
    by (simp only: QP PQ; simp add: algebra_simps)
  show ?thesis by (simp only: expanded pbw_coeff_add pbw_coeff_diff
    zero_QloP zero_QtopPlo zero_PloQ zero_PtopQlo; simp)
qed

lemma adjacent_top_grade_commutator_eq_one:
  fixes P Q Ptop Qtop :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and Ptop: "Ptop\<in>weyl_algebra" and Qtop: "Qtop\<in>weyl_algebra"
    and exact: "op_comp P Q-op_comp Q P=id"
    and Pupper: "\<And>u. u\<in>biv_support (pbw_symbol P) \<Longrightarrow> pair_grade u\<le>-1"
    and Qupper: "\<And>u. u\<in>biv_support (pbw_symbol Q) \<Longrightarrow> pair_grade u\<le>1"
    and Pgrade: "\<And>u. u\<in>biv_support (pbw_symbol Ptop) \<Longrightarrow> pair_grade u=-1"
    and Qgrade: "\<And>u. u\<in>biv_support (pbw_symbol Qtop) \<Longrightarrow> pair_grade u=1"
    and Pcoeff: "\<And>i j. pbw_coeff Ptop i j=(if int i-int j=-1 then pbw_coeff P i j else 0)"
    and Qcoeff: "\<And>i j. pbw_coeff Qtop i j=(if int i-int j=1 then pbw_coeff Q i j else 0)"
  shows "op_comp Ptop Qtop-op_comp Qtop Ptop=id"
proof -
  let ?C = "op_comp Ptop Qtop-op_comp Qtop Ptop"
  have PQtop: "op_comp Ptop Qtop\<in>weyl_algebra" by (rule opposite_weyl_comp[OF Ptop Qtop])
  have QPtop: "op_comp Qtop Ptop\<in>weyl_algebra" by (rule opposite_weyl_comp[OF Qtop Ptop])
  have C: "?C\<in>weyl_algebra" by (rule opposite_weyl_diff[OF PQtop QPtop])
  have PQgrade: "pair_grade u=0" if "u\<in>biv_support (pbw_symbol (op_comp Ptop Qtop))" for u
    using symbol_mul_grade_eq[OF Ptop Qtop Pgrade Qgrade that] by simp
  have QPgrade: "pair_grade u=0" if "u\<in>biv_support (pbw_symbol (op_comp Qtop Ptop))" for u
    using symbol_mul_grade_eq[OF Qtop Ptop Qgrade Pgrade that] by simp
  have Cgrade: "pair_grade u=0" if "u\<in>biv_support (pbw_symbol ?C)" for u
    by (rule symbol_sub_grade_eq[OF PQtop QPtop PQgrade QPgrade that])
  have coeff: "pbw_coeff ?C i j=pbw_coeff (id::complex poly_operator) i j" for i j
  proof (cases "int i-int j=0")
    case True
    have sum: "int i-int j=1+(-1)" using True by simp
    have comparison: "pbw_coeff (op_comp P Q-op_comp Q P) i j=pbw_coeff ?C i j"
      by (rule top_grade_commutator_coeff_eq[OF Q P Qtop Ptop
        Qupper Pupper Qgrade Pgrade Qcoeff Pcoeff sum])
    show ?thesis using comparison exact by simp
  next
    case False
    have avoid: "pair_grade u\<noteq>int i-int j" if "u\<in>biv_support (pbw_symbol ?C)" for u
      using Cgrade[OF that] False by simp
    have zero: "pbw_coeff ?C i j=0"
      by (rule avoided_grade_coeff_zero[OF C avoid refl])
    show ?thesis using False by (auto simp: zero identity_pbw_coeff)
  qed
  show ?thesis by (rule weyl_pbw_injective[OF C _ coeff]) (simp add: weyl_algebra_def)
qed

end
