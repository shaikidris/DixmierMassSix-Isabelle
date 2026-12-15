theory Weyl_PBW_Core
  imports "HOL-Computational_Algebra.Polynomial" "HOL-Library.Function_Algebras"
    "HOL.Vector_Spaces" "Polynomial_Interpolation.Missing_Polynomial"
    "Polynomial_Interpolation.Ring_Hom_Poly"
begin

(* Keep the established short names from HOL polynomial and carrier-ring theories. *)
hide_const (open) Ring_Hom.ring_hom
hide_fact (open) Ring_Hom.ring_hom_def Missing_Polynomial.map_poly_pCons
  Missing_Polynomial.degree_power_eq Ring_Hom_Poly.degree_map_poly

text \<open>Concrete Weyl algebra of polynomial differential operators, PBW extraction,
recovery, Leibniz rule, and exact normal ordering.\<close>

section \<open>Polynomial Endomorphisms\<close>

text \<open>Operators are functions with an explicit linearity carrier predicate.
Their multiplication is composition, not the pointwise multiplication on functions.\<close>

type_synonym 'a poly_operator = "'a poly \<Rightarrow> 'a poly"

definition poly_linear :: "('a::field poly_operator) \<Rightarrow> bool" where
  "poly_linear T \<longleftrightarrow>
    (\<forall>p q. T (p + q) = T p + T q) \<and>
    (\<forall>c p. T (smult c p) = smult c (T p))"

definition op_comp :: "'a poly_operator \<Rightarrow> 'a poly_operator \<Rightarrow> 'a poly_operator" where
  "op_comp T U = (\<lambda>p. T (U p))"
definition op_scalar :: "'a::field \<Rightarrow> 'a poly_operator" where
  "op_scalar c = smult c"
definition x_op :: "'a::field poly_operator" where
  "x_op p = [:0, 1:] * p"
definition y_op :: "'a::field poly_operator" where
  "y_op = pderiv"

lemma poly_vector_space:
  "vector_space (smult :: 'a::field \<Rightarrow> 'a poly \<Rightarrow> 'a poly)"
  by standard (simp_all add: smult_add_left smult_add_right smult_smult)

lemma poly_linear_iff_vector_linear:
  "poly_linear T \<longleftrightarrow> Vector_Spaces.linear smult smult T"
  unfolding poly_linear_def Vector_Spaces.linear_iff
  using poly_vector_space by blast

lemma poly_linear_zero [simp]: "poly_linear 0"
  by (simp add: poly_linear_def)
lemma poly_linear_id [simp]: "poly_linear id"
  by (simp add: poly_linear_def)
lemma poly_linear_scalar [simp]: "poly_linear (op_scalar c)"
  by (simp add: poly_linear_def op_scalar_def smult_add_right smult_smult mult.commute)
lemma poly_linear_add:
  "poly_linear T \<Longrightarrow> poly_linear U \<Longrightarrow> poly_linear (T + U)"
  by (auto simp: poly_linear_def smult_add_right algebra_simps)
lemma poly_linear_diff:
  "poly_linear T \<Longrightarrow> poly_linear U \<Longrightarrow> poly_linear (T - U)"
  by (auto simp: poly_linear_def smult_diff_right algebra_simps)
lemma poly_linear_comp:
  "poly_linear T \<Longrightarrow> poly_linear U \<Longrightarrow> poly_linear (op_comp T U)"
  unfolding op_comp_def comp_def[symmetric]
  by (auto simp: poly_linear_iff_vector_linear intro: Vector_Spaces.linear_compose)
lemma poly_linear_smult:
  "poly_linear T \<Longrightarrow> poly_linear (\<lambda>p. smult c (T p))"
  by (auto simp: poly_linear_def smult_add_right smult_smult mult.commute)
lemma poly_linear_zero_image:
  "poly_linear T \<Longrightarrow> T 0 = 0"
proof -
  assume "poly_linear T"
  then interpret T: Vector_Spaces.linear smult smult T
    unfolding poly_linear_iff_vector_linear .
  show ?thesis by (rule T.zero)
qed
lemma poly_linear_sum:
  "poly_linear T \<Longrightarrow> T (\<Sum>i\<in>A. f i) = (\<Sum>i\<in>A. T (f i))"
proof -
  assume "poly_linear T"
  then interpret T: Vector_Spaces.linear smult smult T
    unfolding poly_linear_iff_vector_linear .
  show ?thesis by (rule T.sum)
qed

lemma op_comp_assoc:
  "op_comp (op_comp T U) V = op_comp T (op_comp U V)"
  by (simp add: op_comp_def)
lemma op_comp_id [simp]: "op_comp id T = T" "op_comp T id = T"
  by (simp_all add: op_comp_def)
lemma op_comp_add_left:
  "op_comp (T + U) V = op_comp T V + op_comp U V"
  by (simp add: op_comp_def fun_eq_iff)
lemma op_comp_add_right:
  "poly_linear T \<Longrightarrow> op_comp T (U + V) = op_comp T U + op_comp T V"
  by (auto simp: op_comp_def fun_eq_iff poly_linear_def)
lemma op_scalar_central:
  "poly_linear T \<Longrightarrow> op_comp (op_scalar c) T = op_comp T (op_scalar c)"
  by (auto simp: poly_linear_def op_comp_def op_scalar_def fun_eq_iff)
lemma poly_linear_power:
  "poly_linear T \<Longrightarrow> poly_linear (T ^^ n)"
  by (induction n) (auto simp: poly_linear_def)

lemma poly_linear_x [simp]: "poly_linear x_op"
  by (simp add: poly_linear_def x_op_def algebra_simps)
lemma poly_linear_y [simp]: "poly_linear y_op"
  by (simp add: poly_linear_def y_op_def pderiv_add pderiv_smult)
lemma yx_commutator:
  "op_comp y_op x_op - op_comp x_op y_op = (id :: 'a::field poly_operator)"
  by (rule ext) (simp add: op_comp_def x_op_def y_op_def pderiv_mult pderiv_pCons)
lemma x_op_monom:
  "x_op (monom c n) = monom c (Suc n)"
  by (simp add: x_op_def monom_altdef power_Suc algebra_simps)
lemma y_op_monom:
  "y_op (monom c n) = monom (of_nat n * c) (n - 1)"
  by (simp add: y_op_def pderiv_monom)
lemma y_op_power_coeff:
  "coeff ((y_op ^^ m) p) n = pochhammer (of_nat (Suc n)) m * coeff p (n + m)"
  by (simp add: y_op_def coeff_higher_pderiv)

lemma x_op_power_apply:
  "(x_op ^^ n) p = [:0, 1:] ^ n * p"
  by (induction n) (simp_all add: x_op_def mult.assoc)
lemma y_op_power_monom_zero:
  assumes "n < m"
  shows "(y_op ^^ m) (monom c n) = 0"
proof (rule poly_eqI)
  fix k
  have "k + m \<noteq> n" using assms by arith
  then show "coeff ((y_op ^^ m) (monom c n)) k = coeff 0 k"
    by (simp add: y_op_power_coeff coeff_monom)
qed
lemma y_op_power_monom:
  assumes "m \<le> n"
  shows "(y_op ^^ m) (monom c n) =
    monom (pochhammer (of_nat (Suc (n - m))) m * c) (n - m)"
proof (rule poly_eqI)
  fix k
  have "k + m = n \<longleftrightarrow> k = n - m" using assms by arith
  then show "coeff ((y_op ^^ m) (monom c n)) k =
    coeff (monom (pochhammer (of_nat (Suc (n - m))) m * c) (n - m)) k"
    by (auto simp: y_op_power_coeff coeff_monom)
qed

section \<open>Weyl Adjunction\<close>

text \<open>The generated algebra is a set inside the linear-operator carrier.
The scalar cases include zero and identity. Composition order remains explicit.\<close>

inductive_set op_adjoin :: "'a::field poly_operator set \<Rightarrow> 'a poly_operator set"
  for G where
  generator: "T \<in> G \<Longrightarrow> T \<in> op_adjoin G"
| scalar: "op_scalar c \<in> op_adjoin G"
| add: "T \<in> op_adjoin G \<Longrightarrow> U \<in> op_adjoin G \<Longrightarrow> T + U \<in> op_adjoin G"
| diff: "T \<in> op_adjoin G \<Longrightarrow> U \<in> op_adjoin G \<Longrightarrow> T - U \<in> op_adjoin G"
| comp: "T \<in> op_adjoin G \<Longrightarrow> U \<in> op_adjoin G \<Longrightarrow> op_comp T U \<in> op_adjoin G"

definition op_subalgebra :: "'a::field poly_operator set \<Rightarrow> bool" where
  "op_subalgebra A \<longleftrightarrow>
    (\<forall>T\<in>A. poly_linear T) \<and>
    (\<forall>c. op_scalar c \<in> A) \<and>
    (\<forall>T\<in>A. \<forall>U\<in>A. T + U \<in> A \<and> T - U \<in> A \<and> op_comp T U \<in> A)"

lemma op_adjoin_linear:
  assumes "\<And>T. T \<in> G \<Longrightarrow> poly_linear T" "T \<in> op_adjoin G"
  shows "poly_linear T"
  using assms(2) by (induction rule: op_adjoin.induct)
    (blast intro: assms(1) poly_linear_scalar poly_linear_add poly_linear_diff poly_linear_comp)+
lemma op_adjoin_subalgebra:
  "(\<And>T. T \<in> G \<Longrightarrow> poly_linear T) \<Longrightarrow> op_subalgebra (op_adjoin G)"
  by (auto simp: op_subalgebra_def intro: op_adjoin_linear op_adjoin.intros)
lemma op_adjoin_least:
  assumes "G \<subseteq> A" "op_subalgebra A"
  shows "op_adjoin G \<subseteq> A"
proof
  fix T assume "T \<in> op_adjoin G"
  then show "T \<in> A"
    by (induction rule: op_adjoin.induct) (use assms in \<open>unfold op_subalgebra_def; blast\<close>)+
qed
lemma op_adjoin_mono:
  "G \<subseteq> H \<Longrightarrow> op_adjoin G \<subseteq> op_adjoin H"
proof
  fix T assume GH: "G \<subseteq> H" and "T \<in> op_adjoin G"
  from \<open>T \<in> op_adjoin G\<close> show "T \<in> op_adjoin H"
    by (induction rule: op_adjoin.induct) (use GH in \<open>blast intro: op_adjoin.intros\<close>)+
qed
lemma op_adjoin_zero [simp]: "0 \<in> op_adjoin G"
proof -
  have "op_scalar 0 = (0 :: 'a poly_operator)" by (rule ext) (simp add: op_scalar_def)
  then show ?thesis using op_adjoin.scalar[of 0 G] by metis
qed
lemma op_adjoin_id [simp]: "id \<in> op_adjoin G"
proof -
  have "op_scalar 1 = (id :: 'a poly_operator)" by (rule ext) (simp add: op_scalar_def)
  then show ?thesis using op_adjoin.scalar[of 1 G] by metis
qed
lemma op_adjoin_smult:
  "T \<in> op_adjoin G \<Longrightarrow> (\<lambda>p. smult c (T p)) \<in> op_adjoin G"
  using op_adjoin.comp[OF op_adjoin.scalar, of T G c]
  by (simp add: op_comp_def op_scalar_def)
lemma op_adjoin_sum:
  "(\<And>i. i \<in> I \<Longrightarrow> f i \<in> op_adjoin G) \<Longrightarrow> (\<Sum>i\<in>I. f i) \<in> op_adjoin G"
  by (induction I rule: infinite_finite_induct) (auto intro: op_adjoin.add)
lemma op_adjoin_power:
  "T \<in> op_adjoin G \<Longrightarrow> (T ^^ n) \<in> op_adjoin G"
proof (induction n)
  case 0 then show ?case using op_adjoin_id[of G] by (simp only: funpow_0 id_def[symmetric])
next
  case (Suc n)
  have "(T ^^ Suc n) = op_comp T (T ^^ n)"
    by (simp add: op_comp_def fun_eq_iff)
  then show ?case using Suc by (metis op_adjoin.comp)
qed

definition weyl_algebra :: "'a::field poly_operator set" where
  "weyl_algebra = op_adjoin {x_op, y_op}"
lemma weyl_x [simp]: "x_op \<in> weyl_algebra"
  by (auto simp: weyl_algebra_def intro: op_adjoin.generator)
lemma weyl_y [simp]: "y_op \<in> weyl_algebra"
  by (auto simp: weyl_algebra_def intro: op_adjoin.generator)
lemma weyl_linear:
  "T \<in> weyl_algebra \<Longrightarrow> poly_linear T"
  unfolding weyl_algebra_def by (rule op_adjoin_linear) auto
lemma weyl_subalgebra: "op_subalgebra weyl_algebra"
  by (auto simp: weyl_algebra_def intro: op_adjoin_subalgebra)
lemma weyl_least:
  "op_subalgebra A \<Longrightarrow> x_op \<in> A \<Longrightarrow> y_op \<in> A \<Longrightarrow> weyl_algebra \<subseteq> A"
  unfolding weyl_algebra_def by (rule op_adjoin_least) auto
lemma weyl_nested_adjoin:
  "G \<subseteq> weyl_algebra \<Longrightarrow> op_adjoin G \<subseteq> weyl_algebra"
  by (rule op_adjoin_least) (auto intro: weyl_subalgebra)

section \<open>Normal Order Span\<close>

definition normal_monomial :: "nat \<Rightarrow> nat \<Rightarrow> 'a::field poly_operator" where
  "normal_monomial a b = op_comp (x_op ^^ a) (y_op ^^ b)"
lemma normal_monomial_apply:
  "normal_monomial a b p = [:0, 1:] ^ a * (pderiv ^^ b) p"
  by (simp add: normal_monomial_def op_comp_def x_op_power_apply y_op_def)
lemma normal_monomial_linear: "poly_linear (normal_monomial a b)"
  unfolding normal_monomial_def by (intro poly_linear_comp poly_linear_power) simp_all
lemma normal_monomial_zero [simp]: "normal_monomial 0 0 = id"
  by (simp add: normal_monomial_def)
lemma x_normal_monomial:
  "op_comp x_op (normal_monomial a b) = normal_monomial (Suc a) b"
  by (rule ext) (simp add: op_comp_def normal_monomial_apply x_op_def algebra_simps)
lemma y_normal_monomial:
  "op_comp y_op (normal_monomial a b) =
    (\<lambda>p. smult (of_nat a) (normal_monomial (a - 1) b p)) + normal_monomial a (Suc b)"
  by (rule ext)
    (simp add: op_comp_def normal_monomial_apply y_op_def pderiv_mult
      pderiv_power pderiv_pCons algebra_simps)

inductive_set normal_span :: "'a::field poly_operator set" where
  monomial: "normal_monomial a b \<in> normal_span"
| zero: "0 \<in> normal_span"
| add: "T \<in> normal_span \<Longrightarrow> U \<in> normal_span \<Longrightarrow> T + U \<in> normal_span"
| smult: "T \<in> normal_span \<Longrightarrow> (\<lambda>p. smult c (T p)) \<in> normal_span"

lemma normal_span_linear:
  "T \<in> normal_span \<Longrightarrow> poly_linear T"
  by (induction rule: normal_span.induct)
    (blast intro: normal_monomial_linear poly_linear_zero poly_linear_add poly_linear_smult)+
lemma normal_span_id: "id \<in> normal_span"
  using normal_span.monomial[of 0 0] by simp
lemma normal_span_scalar: "op_scalar c \<in> normal_span"
  using normal_span.smult[OF normal_span_id, of c]
  by (simp add: op_scalar_def)
lemma normal_span_diff:
  assumes "T \<in> normal_span" "U \<in> normal_span"
  shows "T - U \<in> normal_span"
proof -
  have "(\<lambda>p. smult (-1) (U p)) = - U" by (rule ext) simp
  then have "- U \<in> normal_span" using normal_span.smult[OF assms(2), of "-1"] by simp
  then show ?thesis using normal_span.add[OF assms(1)] by (simp only: diff_conv_add_uminus)
qed
lemma normal_span_left_x:
  "T \<in> normal_span \<Longrightarrow> op_comp x_op T \<in> normal_span"
proof (induction rule: normal_span.induct)
  case (monomial a b) then show ?case by (simp add: x_normal_monomial normal_span.monomial)
next
  case zero then show ?case
    by (simp add: op_comp_def x_op_def zero_fun_def[symmetric] normal_span.zero)
next
  case (add T U)
  then show ?case using op_comp_add_right[OF poly_linear_x, of T U]
    by (metis normal_span.add)
next
  case (smult T c)
  have "op_comp x_op (\<lambda>p. smult c (T p)) = (\<lambda>p. smult c (op_comp x_op T p))"
    by (rule ext) (simp add: op_comp_def x_op_def)
  then show ?case using smult by (metis normal_span.smult)
qed
lemma normal_span_left_y:
  "T \<in> normal_span \<Longrightarrow> op_comp y_op T \<in> normal_span"
proof (induction rule: normal_span.induct)
  case (monomial a b)
  show ?case unfolding y_normal_monomial
    by (intro normal_span.add normal_span.smult normal_span.monomial)
next
  case zero then show ?case
    by (simp add: op_comp_def y_op_def zero_fun_def[symmetric] normal_span.zero)
next
  case (add T U)
  then show ?case using op_comp_add_right[OF poly_linear_y, of T U]
    by (metis normal_span.add)
next
  case (smult T c)
  have "op_comp y_op (\<lambda>p. smult c (T p)) = (\<lambda>p. smult c (op_comp y_op T p))"
    by (rule ext) (simp add: op_comp_def y_op_def pderiv_smult)
  then show ?case using smult by (metis normal_span.smult)
qed

lemma normal_span_left_iterate:
  assumes step: "\<And>U. U \<in> normal_span \<Longrightarrow> op_comp T U \<in> normal_span"
    and "U \<in> normal_span"
  shows "op_comp (T ^^ n) U \<in> normal_span"
proof (induction n)
  case 0 then show ?case using assms(2) by (simp add: id_def[symmetric])
next
  case (Suc n)
  have "op_comp (T ^^ Suc n) U = op_comp T (op_comp (T ^^ n) U)"
    by (simp add: op_comp_def fun_eq_iff)
  then show ?case using step[OF Suc.IH] by (simp only: comp_def)
qed
lemma normal_span_left_monomial:
  assumes "U \<in> normal_span"
  shows "op_comp (normal_monomial a b) U \<in> normal_span"
  unfolding normal_monomial_def op_comp_assoc
  by (intro normal_span_left_iterate normal_span_left_x normal_span_left_y assms)
lemma normal_span_comp:
  assumes "T \<in> normal_span" "U \<in> normal_span"
  shows "op_comp T U \<in> normal_span"
  using assms(1)
proof (induction rule: normal_span.induct)
  case (monomial a b) show ?case by (rule normal_span_left_monomial[OF assms(2)])
next
  case zero
  have "op_comp 0 U = 0" by (rule ext) (simp add: op_comp_def)
  then show ?case by (simp add: zero_fun_def[symmetric] normal_span.zero)
next
  case (add T V)
  then show ?case unfolding op_comp_add_left by (blast intro: normal_span.add)
next
  case (smult T c)
  have "op_comp (\<lambda>p. smult c (T p)) U = (\<lambda>p. smult c (op_comp T U p))"
    by (simp add: op_comp_def)
  then show ?case using smult by (metis normal_span.smult)
qed
lemma normal_span_subalgebra: "op_subalgebra normal_span"
  unfolding op_subalgebra_def
  by (blast intro: normal_span_linear normal_span_scalar normal_span.add normal_span_diff
      normal_span_comp)
lemma normal_monomial_in_weyl: "normal_monomial a b \<in> weyl_algebra"
  unfolding normal_monomial_def weyl_algebra_def
  by (intro op_adjoin.comp op_adjoin_power op_adjoin.generator) auto
lemma normal_span_le_weyl: "normal_span \<subseteq> weyl_algebra"
proof
  fix T assume "T \<in> normal_span"
  then show "T \<in> weyl_algebra"
  proof (induction rule: normal_span.induct)
    case (monomial a b) show ?case by (rule normal_monomial_in_weyl)
  next
    case zero show ?case unfolding weyl_algebra_def by (rule op_adjoin_zero)
  next
    case (add T U) then show ?case unfolding weyl_algebra_def by (blast intro: op_adjoin.add)
  next
    case (smult T c) then show ?case unfolding weyl_algebra_def by (blast intro: op_adjoin_smult)
  qed
qed
lemma weyl_eq_normal_span: "weyl_algebra = normal_span"
proof (rule subset_antisym)
  show "weyl_algebra \<subseteq> normal_span"
  proof (rule weyl_least[OF normal_span_subalgebra])
    show "x_op \<in> normal_span"
      using normal_span_left_x[OF normal_span_id] by simp
    show "y_op \<in> normal_span"
      using normal_span_left_y[OF normal_span_id] by simp
  qed
  show "normal_span \<subseteq> weyl_algebra" by (rule normal_span_le_weyl)
qed

definition normal_list :: "((nat \<times> nat) \<times> 'a::field) list \<Rightarrow> 'a poly_operator" where
  "normal_list ts = (\<lambda>p. sum_list (map (\<lambda>t. smult (snd t)
    (normal_monomial (fst (fst t)) (snd (fst t)) p)) ts))"
lemma normal_list_empty [simp]: "normal_list [] = 0"
  by (rule ext) (simp add: normal_list_def)
lemma normal_list_append:
  "normal_list (ts @ us) = normal_list ts + normal_list us"
  by (rule ext) (simp add: normal_list_def)
lemma normal_list_smult:
  "normal_list (map (\<lambda>t. (fst t, c * snd t)) ts) = (\<lambda>p. smult c (normal_list ts p))"
  by (rule ext) (induction ts; simp add: normal_list_def smult_add_right smult_smult)
lemma normal_span_finite_list:
  "T \<in> normal_span \<Longrightarrow> \<exists>ts. T = normal_list ts"
proof (induction rule: normal_span.induct)
  case (monomial a b)
  have "normal_monomial a b = normal_list [((a,b),1)]"
    by (rule ext) (simp add: normal_list_def)
  then show ?case by blast
next
  case zero
  show ?case by (rule exI[of _ "[]"]) simp
next
  case (add T U)
  then obtain ts us where "T = normal_list ts" "U = normal_list us" by blast
  then show ?case by (rule_tac x="ts @ us" in exI) (simp only: normal_list_append)
next
  case (smult T c)
  then obtain ts where "T = normal_list ts" by blast
  then show ?case by (rule_tac x="map (\<lambda>t. (fst t, c * snd t)) ts" in exI)
    (simp only: normal_list_smult)
qed
lemma weyl_finite_normal_expansion:
  "T \<in> weyl_algebra \<Longrightarrow> \<exists>ts. T = normal_list ts"
  unfolding weyl_eq_normal_span by (rule normal_span_finite_list)

section \<open>Operator Polynomial Evaluation\<close>

text \<open>Horner evaluation of univariate polynomials at linear operators on
polynomials, with scalar multiplication and operator composition.\<close>

definition op_poly_eval :: "'k::field poly_operator \<Rightarrow> 'k poly \<Rightarrow> 'k poly_operator" where
  "op_poly_eval S p = fold_coeffs (\<lambda>a T. op_scalar a + op_comp S T) p 0"

lemma op_poly_eval_zero [simp]: "op_poly_eval S 0 = 0"
  by (simp add: op_poly_eval_def)

lemma op_poly_eval_pCons:
  assumes linear: "poly_linear S"
  shows "op_poly_eval S (pCons a p) = op_scalar a + op_comp S (op_poly_eval S p)"
  by (cases "p=0"; cases "a=0")
    (use linear in \<open>simp_all add: op_poly_eval_def fold_coeffs_pCons_coeff_not_0_eq
      fold_coeffs_pCons_not_0_0_eq op_comp_def op_scalar_def fun_eq_iff
      poly_linear_zero_image\<close>)

lemma op_poly_eval_const:
  "poly_linear S \<Longrightarrow> op_poly_eval S [:a:] = op_scalar a"
  by (simp add: op_poly_eval_pCons op_comp_def fun_eq_iff poly_linear_zero_image)

lemma op_poly_eval_linear:
  "poly_linear S \<Longrightarrow> poly_linear (op_poly_eval S p)"
  by (induction p) (auto simp: op_poly_eval_pCons intro: poly_linear_add poly_linear_comp)

lemma op_poly_eval_add:
  assumes linear: "poly_linear S"
  shows "op_poly_eval S (p+q) = op_poly_eval S p + op_poly_eval S q"
proof (induction p q rule: poly_induct2)
  case 0
  show ?case by simp
next
  case (pCons a p b q)
  show ?case
    by (simp only: add_pCons op_poly_eval_pCons[OF linear] pCons.IH
      op_comp_add_right[OF linear];
      simp add: op_scalar_def fun_eq_iff smult_add_left add_ac)
qed


lemma op_poly_eval_smult:
  assumes linear: "poly_linear S"
  shows "op_poly_eval S (smult a p) = (\<lambda>v. smult a (op_poly_eval S p v))"
  by (induction p)
    (use linear in \<open>auto simp: op_poly_eval_pCons op_comp_def op_scalar_def
      fun_eq_iff poly_linear_def smult_add_right smult_smult algebra_simps\<close>)

lemma op_poly_eval_mult:
  assumes linear: "poly_linear S"
  shows "op_poly_eval S (p*q) = op_comp (op_poly_eval S p) (op_poly_eval S q)"
  by (induction p)
    (use linear in \<open>auto simp: op_poly_eval_pCons op_poly_eval_add op_poly_eval_smult
      op_comp_def op_scalar_def fun_eq_iff poly_linear_zero_image
      smult_add_right smult_smult\<close>)

lemma op_poly_eval_one:
  "poly_linear S \<Longrightarrow> op_poly_eval S 1 = id"
  by (simp add: one_pCons op_poly_eval_const op_scalar_def fun_eq_iff)

lemma op_poly_eval_X:
  "poly_linear S \<Longrightarrow> op_poly_eval S [:0,1:] = S"
  by (simp add: op_poly_eval_pCons op_poly_eval_const op_comp_def op_scalar_def fun_eq_iff
      poly_linear_zero_image)

lemma op_poly_eval_diff:
  assumes linear: "poly_linear S"
  shows "op_poly_eval S (p-q) = op_poly_eval S p - op_poly_eval S q"
proof -
  have "op_poly_eval S p = op_poly_eval S (p-q) + op_poly_eval S q"
    using op_poly_eval_add[OF linear, of "p-q" q] by simp
  then show ?thesis by simp
qed

lemma op_poly_eval_pcompose:
  assumes linear: "poly_linear S"
  shows "op_poly_eval S (pcompose p q) = op_poly_eval (op_poly_eval S q) p"
proof -
  have evaluated_linear: "poly_linear (op_poly_eval S q)"
    by (rule op_poly_eval_linear[OF linear])
  show ?thesis
    by (induction p)
      (simp_all add: pcompose_pCons op_poly_eval_add[OF linear]
        op_poly_eval_mult[OF linear] op_poly_eval_const[OF linear]
        op_poly_eval_pCons[OF evaluated_linear])
qed

lemma op_poly_eval_commute:
  assumes "poly_linear S"
  shows "op_comp (op_poly_eval S p) (op_poly_eval S q) =
    op_comp (op_poly_eval S q) (op_poly_eval S p)"
  using op_poly_eval_mult[OF assms, of p q] op_poly_eval_mult[OF assms, of q p]
  by (simp add: mult.commute)

lemma op_poly_eval_weyl_carrier:
  assumes carrier: "S \<in> weyl_algebra"
  shows "op_poly_eval S p \<in> weyl_algebra"
proof -
  have linear: "poly_linear S" by (rule weyl_linear[OF carrier])
  show ?thesis
  proof (induction p)
    case 0
    show ?case unfolding weyl_algebra_def by (simp only: op_poly_eval_zero; rule op_adjoin_zero)
  next
    case (pCons a p)
    have scalar: "op_scalar a \<in> weyl_algebra"
      unfolding weyl_algebra_def by (rule op_adjoin.scalar)
    have composed: "op_comp S (op_poly_eval S p) \<in> weyl_algebra"
      using carrier pCons.IH unfolding weyl_algebra_def by (rule op_adjoin.comp)
    show ?case unfolding op_poly_eval_pCons[OF linear]
      using scalar composed unfolding weyl_algebra_def by (rule op_adjoin.add)
  qed
qed

lemma op_poly_eval_eigen:
  assumes linear: "poly_linear S" and eigen: "S v = smult c v"
  shows "op_poly_eval S p v = smult (poly p c) v"
  by (induction p)
    (use linear eigen in \<open>auto simp: op_poly_eval_pCons op_comp_def op_scalar_def
      poly_linear_def smult_add_left smult_smult algebra_simps\<close>)

definition euler_yx :: "'k::field poly_operator" where
  "euler_yx = op_comp y_op x_op"

lemma euler_yx_linear: "poly_linear (euler_yx :: 'k::field poly_operator)"
  unfolding euler_yx_def by (intro poly_linear_comp) simp_all

lemma euler_yx_eigen:
  "(euler_yx :: 'k::field poly_operator) ([:0,1:]^n) = smult (of_nat (Suc n)) ([:0,1:]^n)"
proof -
  have power: "[:0,1:] * ([:0,1:]^n) = ([:0,1:]::'k poly)^Suc n" by simp
  show ?thesis unfolding euler_yx_def op_comp_def x_op_def y_op_def
    by (simp only: power pderiv_power_Suc pderiv_pCons pderiv_singleton; simp)
qed

lemma aeval_yx_apply_Xpow:
  "op_poly_eval (euler_yx :: 'k::field poly_operator) p ([:0,1:]^n) =
    smult (poly p (of_nat (Suc n))) ([:0,1:]^n)"
  by (rule op_poly_eval_eigen[OF euler_yx_linear euler_yx_eigen])

lemma aeval_yx_injective:
  "inj (op_poly_eval (euler_yx :: 'k::field_char_0 poly_operator))"
proof (rule injI)
  fix p q :: "'k poly"
  assume equal_eval: "op_poly_eval (euler_yx :: 'k poly_operator) p = op_poly_eval euler_yx q"
  have eigenvalue_equalities: "poly p (of_nat (Suc n)) = poly q (of_nat (Suc n))" for n
  proof -
    have eval: "smult (poly p (of_nat (Suc n))) ([:0,1:]^n) =
      smult (poly q (of_nat (Suc n))) ([:0,1:]^n)"
      using fun_cong[OF equal_eval, of "[:0,1:]^n"] by (simp only: aeval_yx_apply_Xpow)
    show ?thesis using arg_cong[OF eval, of "\<lambda>r. coeff r n"] by (simp add: coeff_linear_power)
  qed
  have eigeneigenvalue_equalities_injective: "inj (\<lambda>n::nat. (of_nat (Suc n)::'k))"
    by (auto intro: injI)
  have eigeneigenvalue_equalities_inj_on: "inj_on (\<lambda>n::nat. (of_nat (Suc n)::'k)) UNIV"
    using eigeneigenvalue_equalities_injective unfolding inj_def inj_on_def by blast
  have eigeneigenvalue_equalities_infinite: "infinite (range (\<lambda>n::nat. (of_nat (Suc n)::'k)))"
    using finite_image_iff[OF eigeneigenvalue_equalities_inj_on]
    by simp
  have all_roots: "range (\<lambda>n::nat. (of_nat (Suc n)::'k)) \<subseteq> {x. poly (p-q) x = 0}"
    using eigenvalue_equalities by auto
  have "p-q=0"
  proof (rule ccontr)
    assume nonzero: "p-q \<noteq> 0"
    have "finite {x. poly (p-q) x = 0}" by (rule poly_roots_finite[OF nonzero])
    then have "finite (range (\<lambda>n::nat. (of_nat (Suc n)::'k)))"
      by (rule finite_subset[OF all_roots])
    then show False using eigeneigenvalue_equalities_infinite by simp
  qed
  then show "p=q" by simp
qed

text \<open>The next theorem is the linear-operator specialization of the
source's generic algebra theorem. Its explicit linearity premises encode
membership of the source endomorphism carrier.\<close>

lemma polynomial_aeval_intertwining:
  assumes s_linear: "poly_linear s" and u_linear: "poly_linear u"
    and c_linear: "poly_linear c"
    and intertwines: "op_comp u s = op_comp (s+c) u"
  shows "op_comp u (op_poly_eval s p) = op_comp (op_poly_eval (s+c) p) u"
proof -
  have shifted_linear: "poly_linear (s+c)" by (rule poly_linear_add[OF s_linear c_linear])
  show ?thesis
  proof (induction p)
    case 0
    show ?case using poly_linear_zero_image[OF u_linear]
      by (simp add: op_comp_def fun_eq_iff)
  next
    case (pCons a p)
    have scalars: "op_comp u (op_scalar a) = op_comp (op_scalar a) u"
      using op_scalar_central[OF u_linear, of a] by simp
    have step: "op_comp u (op_comp s (op_poly_eval s p)) =
      op_comp (s+c) (op_comp u (op_poly_eval s p))"
      using intertwines op_comp_assoc by metis
    show ?case
      by (simp only: op_poly_eval_pCons[OF s_linear]
        op_poly_eval_pCons[OF shifted_linear] op_comp_add_right[OF u_linear]
        op_comp_add_left scalars step pCons.IH op_comp_assoc)
  qed
qed

lemma yOp_aeval_yx_shift:
  fixes p :: "'k::field poly"
  shows "op_comp y_op (op_poly_eval euler_yx p) =
    op_comp (op_poly_eval (euler_yx+id) p) y_op"
proof -
  have intertwines: "op_comp y_op euler_yx = op_comp (euler_yx+id) y_op"
    by (rule ext) (simp add: euler_yx_def op_comp_def x_op_def y_op_def
      pderiv_mult pderiv_add pderiv_pCons algebra_simps)
  show ?thesis by (rule polynomial_aeval_intertwining[OF euler_yx_linear
    poly_linear_y poly_linear_id intertwines])
qed

lemma xOp_aeval_yx_shift:
  fixes p :: "'k::field poly"
  shows "op_comp x_op (op_poly_eval euler_yx p) =
    op_comp (op_poly_eval (euler_yx-id) p) x_op"
proof -
  have minus_identity_linear: "poly_linear (-id :: 'k poly_operator)"
    by (rule poly_linear_diff[where T="0 :: 'k poly_operator" and U=id, simplified])
  have intertwines: "op_comp x_op euler_yx = op_comp (euler_yx+(-id)) x_op"
    by (rule ext) (simp add: euler_yx_def op_comp_def x_op_def y_op_def
      pderiv_mult pderiv_pCons algebra_simps)
  have shift: "op_comp x_op (op_poly_eval euler_yx p) =
    op_comp (op_poly_eval (euler_yx+(-id)) p) x_op"
    by (rule polynomial_aeval_intertwining[OF euler_yx_linear
      poly_linear_x minus_identity_linear intertwines])
  show ?thesis using shift by simp
qed

section \<open>PBW Extraction\<close>

text \<open>The prescribed finite-difference extraction is defined on every
polynomial function. In particular it applies to every linear endomorphism;
finite normal-order support is not part of its definition.\<close>

definition coeff_poly :: "'a::field poly_operator \<Rightarrow> nat \<Rightarrow> 'a poly" where
  "coeff_poly T j = smult (inverse (of_nat (fact j)))
    (\<Sum>k\<in>{..<Suc j}. smult ((-1) ^ (j - k) * of_nat (j choose k))
      ([:0, 1:] ^ (j - k) * T ([:0, 1:] ^ k)))"
definition pbw_coeff :: "'a::field poly_operator \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "pbw_coeff T i j = coeff (coeff_poly T j) i"

lemma smult_sum_right:
  "smult c (\<Sum>i\<in>A. f i) = (\<Sum>i\<in>A. smult c (f i))"
  by (fact Missing_Polynomial.smult_sum2)

lemma coeff_poly_zero_order [simp]: "coeff_poly T 0 = T 1"
  by (simp add: coeff_poly_def)
lemma coeff_poly_zero [simp]: "coeff_poly 0 j = 0"
  by (simp add: coeff_poly_def)
lemma coeff_poly_add:
  "coeff_poly (T + U) j = coeff_poly T j + coeff_poly U j"
  by (simp add: coeff_poly_def algebra_simps smult_add_right sum.distrib)
lemma coeff_poly_smult:
  "coeff_poly (\<lambda>p. smult c (T p)) j = smult c (coeff_poly T j)"
  by (simp add: coeff_poly_def smult_sum_right smult_smult smult_add_right algebra_simps)
lemma pbw_coeff_add:
  "pbw_coeff (T + U) i j = pbw_coeff T i j + pbw_coeff U i j"
  by (simp add: pbw_coeff_def coeff_poly_add)
lemma pbw_coeff_smult:
  "pbw_coeff (\<lambda>p. smult c (T p)) i j = c * pbw_coeff T i j"
  by (simp add: pbw_coeff_def coeff_poly_smult)

section \<open>PBW Recovery\<close>

definition falling_coeff :: "nat \<Rightarrow> nat \<Rightarrow> 'a::field" where
  "falling_coeff n m = (if m \<le> n then pochhammer (of_nat (Suc (n - m))) m else 0)"
lemma derivative_monomial_falling:
  "(pderiv ^^ b) (monom c k) = monom (falling_coeff k b * c) (k - b)"
  by (cases "b \<le> k")
     (simp_all add: falling_coeff_def y_op_def[symmetric] y_op_power_monom y_op_power_monom_zero)
lemma derivative_X_power_falling:
  "(pderiv ^^ b) ([:0, 1:] ^ k) = smult (falling_coeff k b) ([:0, 1:] ^ (k - b))"
  using derivative_monomial_falling[of b 1 k]
  by (simp add: monom_altdef)
lemma higher_derivative_translate:
  "(pderiv ^^ b) (pcompose p [:c, 1:]) = pcompose ((pderiv ^^ b) p) [:c, 1:]"
  by (induction b) (simp_all add: pderiv_pcompose pderiv_pCons)
lemma pcompose_power_local:
  "pcompose (p ^ n) q = pcompose p q ^ n"
  by (rule Ring_Hom_Poly.pcompose_hom.hom_power)
lemma coeff_X_power_local:
  "coeff ([:0, 1:] ^ j) b = (if b = j then 1 else 0 :: 'a::field)"
proof -
  have "([:0, 1:] :: 'a poly) ^ j = monom 1 j" by (simp add: monom_altdef)
  then show ?thesis by (simp add: coeff_monom)
qed
lemma pochhammer_one_factorial_cast:
  "pochhammer (1::'a::field) b = of_nat (fact b)"
  using pochhammer_of_nat[of 1 b, where ?'a='a] pochhammer_fact[of b, where ?'a=nat]
  by simp
lemma derivative_shift_power_at_one:
  "poly ((pderiv ^^ b) ([:-1, 1:] ^ j)) 1 = (if j = b then of_nat (fact j) else 0 :: 'a::field)"
proof -
  have shift: "[:-1, 1:] ^ j = pcompose ([:0, 1:] ^ j) [:-1, 1:]"
    by (simp add: pcompose_power_local pcompose_pCons)
  show ?thesis
    unfolding shift higher_derivative_translate
    by (simp add: poly_pcompose poly_0_coeff_0 coeff_higher_pderiv
      coeff_X_power_local pochhammer_one_factorial_cast)
qed
lemma binomial_shift_power:
  "([:-1, 1:] :: 'a::field poly) ^ j =
    (\<Sum>k\<in>{..<Suc j}. smult ((-1) ^ (j - k) * of_nat (j choose k)) ([:0, 1:] ^ k))"
proof -
  have shift: "([:-1, 1:] :: 'a poly) = [:0, 1:] + (-1)"
    by (rule poly_eqI) (simp add: coeff_pCons split: nat.split)
  show ?thesis unfolding shift binomial_ring
    by (simp add: lessThan_Suc_atMost of_nat_poly one_pCons poly_const_pow algebra_simps)
qed
lemma alternating_binomial_falling:
  "(\<Sum>k\<in>{..<Suc j}. (-1) ^ (j - k) * of_nat (j choose k) * falling_coeff k b) =
    (if j = b then of_nat (fact j) else 0 :: 'a::field)"
proof -
  have eq: "poly ((pderiv ^^ b) (([:-1, 1:] :: 'a poly) ^ j)) 1 =
    (\<Sum>k\<in>{..<Suc j}. (-1) ^ (j - k) * of_nat (j choose k) * falling_coeff k b)"
    by (subst binomial_shift_power)
       (simp only: higher_pderiv_sum higher_pderiv_smult derivative_X_power_falling
         poly_sum poly_smult poly_power; simp)
  show ?thesis using eq[symmetric] by (simp only: derivative_shift_power_at_one)
qed

lemma normal_monomial_X_power:
  "normal_monomial a b ([:0, 1:] ^ k) =
    smult (falling_coeff k b) ([:0, 1:] ^ a * [:0, 1:] ^ (k - b))"
  by (simp add: normal_monomial_apply derivative_X_power_falling)
lemma normal_coefficient_term:
  assumes "k \<le> j"
  shows "smult ((-1) ^ (j-k) * of_nat (j choose k))
      ([:0, 1:] ^ (j-k) * normal_monomial a b ([:0, 1:] ^ k)) =
    smult ((-1) ^ (j-k) * of_nat (j choose k) * falling_coeff k b)
      ([:0, 1:] ^ (a+j-b))"
proof (cases "b \<le> k")
  case True
  have ex: "(j-k) + (a + (k-b)) = a+j-b" using assms True by arith
  show ?thesis
    by (simp add: normal_monomial_X_power smult_smult power_add[symmetric] ex)
next
  case False then show ?thesis by (simp add: normal_monomial_X_power falling_coeff_def)
qed
lemma coeff_poly_normal_monomial:
  "coeff_poly (normal_monomial a b :: 'a::field_char_0 poly_operator) j =
    (if j = b then [:0, 1:] ^ a else 0)"
proof -
  have terms: "(\<Sum>k\<in>{..<Suc j}. smult ((-1) ^ (j-k) * of_nat (j choose k))
      ([:0, 1:] ^ (j-k) * normal_monomial a b ([:0, 1:] ^ k))) =
    smult (\<Sum>k\<in>{..<Suc j}. (-1) ^ (j-k) * of_nat (j choose k) * falling_coeff k b)
      ([:0, 1:] ^ (a+j-b))"
    unfolding smult_sum
    by (intro sum.cong refl normal_coefficient_term) auto
  show ?thesis
    unfolding coeff_poly_def terms alternating_binomial_falling
    by (cases "j = b") (simp_all add: smult_smult)
qed
lemma pbw_coeff_normal_monomial:
  "pbw_coeff (normal_monomial a b :: 'a::field_char_0 poly_operator) i j =
    (if i = a \<and> j = b then 1 else 0)"
  by (simp add: pbw_coeff_def coeff_poly_normal_monomial coeff_X_power_local)

section \<open>Polynomial Leibniz\<close>

text \<open>Natural-number falling factorials defined recursively by
\<open>falling n 0 = 1\<close> and \<open>falling n (k + 1) = (n - k) * falling n k\<close>, computed in
\<^typ>\<open>nat\<close> before casting to the coefficient field.\<close>

fun nat_desc_factorial :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "nat_desc_factorial n 0 = 1"
| "nat_desc_factorial n (Suc k) = (n - k) * nat_desc_factorial n k"

lemma nat_desc_factorial_eq_product:
  "nat_desc_factorial n k = (\<Prod>r<k. n-r)"
  by (induction k) (simp_all add: mult.commute)

lemma nat_desc_factorial_overflow:
  "n < k \<Longrightarrow> nat_desc_factorial n k = 0"
  by (auto simp: nat_desc_factorial_eq_product prod_zero_iff intro!: bexI[of _ n])

lemma derivative_X_power_desc_factorial:
  "(pderiv ^^ k) ([:0, 1:] ^ n :: 'a::field poly) =
    smult (of_nat (nat_desc_factorial n k)) ([:0, 1:] ^ (n-k))"
  by (induction k)
     (simp_all add: pderiv_smult pderiv_power pderiv_pCons of_nat_mult mult.commute)

lemma binomial_step_weighted_sum:
  fixes F :: "nat \<Rightarrow> 'a::comm_semiring_1"
  shows "(\<Sum>k\<le>Suc n. of_nat (Suc n choose k) * F k) =
    (\<Sum>k\<le>n. of_nat (n choose k) * F k) +
    (\<Sum>k\<le>n. of_nat (n choose k) * F (Suc k))"
proof -
  have shift: "(\<Sum>k\<le>n. of_nat (n choose k) * F k) =
    F 0 + (\<Sum>k\<le>n. of_nat (n choose Suc k) * F (Suc k))"
  proof -
    have "(\<Sum>k\<le>Suc n. of_nat (n choose k) * F k) =
      F 0 + (\<Sum>k\<le>n. of_nat (n choose Suc k) * F (Suc k))"
      by (subst sum.atMost_Suc_shift) simp
    then show ?thesis by (simp add: binomial_eq_0)
  qed
  show ?thesis
    by (subst sum.atMost_Suc_shift)
       (simp only: binomial_n_0 binomial_Suc_Suc of_nat_1 mult_1_left of_nat_add
          distrib_right sum.distrib; simp only: shift add.assoc add.commute add.left_commute)
qed

lemma pderiv_finite_sum:
  "pderiv (\<Sum>i\<in>A. f i) = (\<Sum>i\<in>A. pderiv (f i))"
  using higher_pderiv_sum[of 1 f A] by simp

lemma higher_pderiv_leibniz:
  fixes p q :: "'a::field poly"
  shows "(pderiv ^^ n) (p * q) =
    (\<Sum>k\<le>n. of_nat (n choose k) * (pderiv ^^ k) p * (pderiv ^^ (n-k)) q)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?F = "\<lambda>k. (pderiv ^^ k) p * (pderiv ^^ (Suc n-k)) q"
  have step_term: "pderiv (of_nat (n choose k) * (pderiv ^^ k) p * (pderiv ^^ (n-k)) q) =
    of_nat (n choose k) * ?F k + of_nat (n choose k) * ?F (Suc k)"
    if "k \<le> n" for k
  proof -
    have diff: "Suc n - k = Suc (n-k)" using that by arith
    show ?thesis
      by (simp add: diff of_nat_poly pderiv_mult pderiv_smult pderiv_pCons smult_add_right
          algebra_simps)
  qed
  have "(pderiv ^^ Suc n) (p*q) =
      pderiv (\<Sum>k\<le>n. of_nat (n choose k) * (pderiv ^^ k) p * (pderiv ^^ (n-k)) q)"
    by (simp only: funpow.simps comp_apply Suc.IH)
  also have "\<dots> = (\<Sum>k\<le>n. of_nat (n choose k) * ?F k + of_nat (n choose k) * ?F (Suc k))"
    by (simp only: pderiv_finite_sum) (intro sum.cong refl step_term; simp)
  also have "\<dots> = (\<Sum>k\<le>n. of_nat (n choose k) * ?F k) +
      (\<Sum>k\<le>n. of_nat (n choose k) * ?F (Suc k))"
    by (rule sum.distrib)
  also have "\<dots> = (\<Sum>k\<le>Suc n. of_nat (Suc n choose k) * ?F k)"
    by (rule binomial_step_weighted_sum[symmetric])
  finally show ?case by (simp only: mult.assoc)
qed

lemma higher_pderiv_mul_X_power:
  fixes p :: "'a::field poly"
  shows "(pderiv ^^ j) ([:0, 1:] ^ i * p) =
    (\<Sum>k\<le>min i j. smult (of_nat ((j choose k) * nat_desc_factorial i k))
       ([:0, 1:] ^ (i-k) * (pderiv ^^ (j-k)) p))"
proof -
  let ?F = "\<lambda>k. smult (of_nat ((j choose k) * nat_desc_factorial i k))
    ([:0, 1:] ^ (i-k) * (pderiv ^^ (j-k)) p)"
  have "(pderiv ^^ j) ([:0, 1:] ^ i * p) = (\<Sum>k\<le>j. ?F k)"
    by (subst higher_pderiv_leibniz)
       (simp add: derivative_X_power_desc_factorial of_nat_poly of_nat_mult mult.commute)
  also have "\<dots> = (\<Sum>k\<le>min i j. ?F k)"
  proof (rule sum.mono_neutral_right)
    show "finite {..j}" by simp
    show "{..min i j} \<subseteq> {..j}" by auto
    show "\<forall>k\<in>{..j} - {..min i j}. ?F k = 0"
      by (auto simp: nat_desc_factorial_overflow)
  qed
  finally show ?thesis .
qed

section \<open>PBW Finite Coordinates\<close>

definition normal_list_coeff :: "((nat \<times> nat) \<times> 'a::field) list \<Rightarrow> nat \<times> nat \<Rightarrow> 'a" where
  "normal_list_coeff ts u = sum_list (map (\<lambda>t. if fst t = u then snd t else 0) ts)"
definition finite_normal_sum :: "(nat \<times> nat) set \<Rightarrow> (nat \<times> nat \<Rightarrow> 'a::field) \<Rightarrow> 'a poly_operator" where
  "finite_normal_sum S c = (\<lambda>p. \<Sum>u\<in>S. smult (c u) (normal_monomial (fst u) (snd u) p))"
lemma finite_normal_sum_zero [simp]: "finite_normal_sum S (\<lambda>_. 0) = 0"
  by (rule ext) (simp add: finite_normal_sum_def)
lemma finite_normal_sum_add:
  "finite_normal_sum S (\<lambda>u. c u + d u) = finite_normal_sum S c + finite_normal_sum S d"
  by (rule ext) (simp add: finite_normal_sum_def smult_add_left sum.distrib)
lemma finite_normal_sum_single:
  assumes "finite S" "u \<in> S"
  shows "finite_normal_sum S (\<lambda>v. if v = u then c else 0) =
    (\<lambda>p. smult c (normal_monomial (fst u) (snd u) p))"
proof -
  have hterm: "smult (if v = u then c else 0) (normal_monomial (fst v) (snd v) p) =
    (if v = u then smult c (normal_monomial (fst u) (snd u) p) else 0)" for v p
    by auto
  show ?thesis using assms by (rule_tac ext) (simp add: finite_normal_sum_def hterm sum.delta)
qed
lemma normal_list_coeff_Nil [simp]: "normal_list_coeff [] u = 0"
  by (simp add: normal_list_coeff_def)
lemma normal_list_coeff_Cons:
  "normal_list_coeff (t#ts) u = (if fst t = u then snd t else 0) + normal_list_coeff ts u"
  by (simp add: normal_list_coeff_def)
lemma normal_list_Cons:
  "normal_list (t#ts) = (\<lambda>p. smult (snd t) (normal_monomial (fst (fst t)) (snd (fst t)) p)) + normal_list ts"
  by (rule ext) (simp add: normal_list_def)
lemma normal_list_as_finite_sum:
  assumes "finite S" "fst ` set ts \<subseteq> S"
  shows "normal_list ts = finite_normal_sum S (normal_list_coeff ts)"
  using assms(2)
proof (induction ts)
  case Nil then show ?case by (simp add: normal_list_coeff_def)
next
  case (Cons t ts)
  have key: "fst t \<in> S" and tail: "fst ` set ts \<subseteq> S" using Cons.prems by auto
  have coords: "normal_list_coeff (t#ts) =
    (\<lambda>u. (if u = fst t then snd t else 0) + normal_list_coeff ts u)"
    by (rule ext) (simp add: normal_list_coeff_Cons eq_commute)
  show ?case
    unfolding coords finite_normal_sum_add finite_normal_sum_single[OF assms(1) key]
      normal_list_Cons Cons.IH[OF tail] by simp
qed
lemma pbw_coeff_normal_list:
  "pbw_coeff (normal_list ts :: 'a::field_char_0 poly_operator) i j = normal_list_coeff ts (i,j)"
proof (induction ts)
  case Nil show ?case by (simp add: pbw_coeff_def zero_fun_def[symmetric])
next
  case (Cons t ts)
  show ?case
    by (simp only: normal_list_Cons pbw_coeff_add pbw_coeff_smult
      pbw_coeff_normal_monomial normal_list_coeff_Cons Cons.IH; auto simp: prod_eq_iff)
qed

lemma finite_normal_sum_empty [simp]: "finite_normal_sum {} c = 0"
  by (rule ext) (simp add: finite_normal_sum_def)
lemma finite_normal_sum_insert:
  "finite S \<Longrightarrow> u \<notin> S \<Longrightarrow> finite_normal_sum (insert u S) c =
    (\<lambda>p. smult (c u) (normal_monomial (fst u) (snd u) p)) + finite_normal_sum S c"
  by (rule ext) (simp add: finite_normal_sum_def)
lemma pbw_coeff_finite_normal_sum:
  assumes "finite S"
  shows "pbw_coeff (finite_normal_sum S c :: 'a::field_char_0 poly_operator) i j =
    (if (i,j) \<in> S then c (i,j) else 0)"
  using assms
proof (induction S)
  case empty show ?case by (simp add: pbw_coeff_def zero_fun_def[symmetric])
next
  case (insert u S)
  show ?case
    unfolding finite_normal_sum_insert[OF insert.hyps]
    by (simp only: pbw_coeff_add pbw_coeff_smult pbw_coeff_normal_monomial insert.IH;
      use insert.hyps in \<open>auto simp: prod_eq_iff split: if_splits\<close>)
qed
lemma normal_list_coeff_outside:
  "u \<notin> fst ` set ts \<Longrightarrow> normal_list_coeff ts u = 0"
  by (induction ts) (auto simp: normal_list_coeff_def)
lemma weyl_pbw_finite_support:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "finite {u. pbw_coeff T (fst u) (snd u) \<noteq> 0}"
proof -
  obtain ts where T: "T = normal_list ts" using weyl_finite_normal_expansion[OF assms] by blast
  have "{u. pbw_coeff T (fst u) (snd u) \<noteq> 0} \<subseteq> fst ` set ts"
    unfolding T pbw_coeff_normal_list by (auto dest: normal_list_coeff_outside)
  then show ?thesis by (rule finite_subset) simp
qed
lemma weyl_pbw_reconstruction:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)"
  shows "\<exists>S. finite S \<and> T = finite_normal_sum S (\<lambda>u. pbw_coeff T (fst u) (snd u))"
proof -
  obtain ts where T: "T = normal_list ts" using weyl_finite_normal_expansion[OF assms] by blast
  show ?thesis
    by (rule exI[of _ "fst ` set ts"])
       (simp add: T pbw_coeff_normal_list normal_list_as_finite_sum)
qed
lemma finite_normal_sum_injective_on:
  assumes "finite S"
    and "finite_normal_sum S c = (finite_normal_sum S d :: 'a::field_char_0 poly_operator)"
    and "u \<in> S"
  shows "c u = d u"
proof -
  have "pbw_coeff (finite_normal_sum S c) (fst u) (snd u) =
    pbw_coeff (finite_normal_sum S d) (fst u) (snd u)" using assms(2) by simp
  then show ?thesis using assms(1,3) by (simp add: pbw_coeff_finite_normal_sum)
qed

lemma finite_normal_sum_restrict_support:
  assumes "finite S" "{u. c u \<noteq> 0} \<subseteq> S"
  shows "finite_normal_sum S c = finite_normal_sum {u. c u \<noteq> 0} c"
  unfolding finite_normal_sum_def
  by (rule ext, rule sum.mono_neutral_right[OF assms]) auto
lemma weyl_exists_finite_coordinates:
  assumes "T \<in> (weyl_algebra :: 'a::field poly_operator set)"
  shows "\<exists>c. finite {u. c u \<noteq> 0} \<and> finite_normal_sum {u. c u \<noteq> 0} c = T"
proof -
  obtain ts where T: "T = normal_list ts" using weyl_finite_normal_expansion[OF assms] by blast
  let ?c = "normal_list_coeff ts"
  let ?S = "fst ` set ts"
  have sub: "{u. ?c u \<noteq> 0} \<subseteq> ?S" by (auto dest: normal_list_coeff_outside)
  have fin: "finite {u. ?c u \<noteq> 0}" by (rule finite_subset[OF sub]) simp
  have rep: "T = finite_normal_sum ?S ?c"
    unfolding T by (rule normal_list_as_finite_sum) auto
  show ?thesis
    by (rule exI[of _ ?c])
       (use fin rep finite_normal_sum_restrict_support[OF _ sub] in auto)
qed
lemma pbw_coeff_finite_coordinates:
  assumes "finite {u. c u \<noteq> 0}"
  shows "pbw_coeff (finite_normal_sum {u. c u \<noteq> 0} c :: 'a::field_char_0 poly_operator) i j = c (i,j)"
  by (simp add: pbw_coeff_finite_normal_sum[OF assms])
lemma finite_coordinates_unique:
  assumes "finite {u. c u \<noteq> 0}" "finite {u. d u \<noteq> 0}"
    "finite_normal_sum {u. c u \<noteq> 0} c = (finite_normal_sum {u. d u \<noteq> 0} d :: 'a::field_char_0 poly_operator)"
  shows "c = d"
proof (rule ext)
  fix u
  have "pbw_coeff (finite_normal_sum {u. c u \<noteq> 0} c) (fst u) (snd u) =
    pbw_coeff (finite_normal_sum {u. d u \<noteq> 0} d) (fst u) (snd u)"
    using assms(3) by simp
  then show "c u = d u"
    by (simp add: pbw_coeff_finite_coordinates[OF assms(1)]
        pbw_coeff_finite_coordinates[OF assms(2)])
qed

lemma weyl_pbw_injective:
  assumes "T \<in> (weyl_algebra :: 'a::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
    "\<And>i j. pbw_coeff T i j = pbw_coeff U i j"
  shows "T = U"
proof -
  obtain c where cfin: "finite {u. c u \<noteq> 0}" and cT: "finite_normal_sum {u. c u \<noteq> 0} c = T"
    using weyl_exists_finite_coordinates[OF assms(1)] by blast
  obtain d where dfin: "finite {u. d u \<noteq> 0}" and dU: "finite_normal_sum {u. d u \<noteq> 0} d = U"
    using weyl_exists_finite_coordinates[OF assms(2)] by blast
  have cd: "c = d"
  proof (rule ext)
    fix u
    have "c u = pbw_coeff T (fst u) (snd u)"
      using pbw_coeff_finite_coordinates[OF cfin, of "fst u" "snd u"] cT by simp
    also have "... = pbw_coeff U (fst u) (snd u)" by (rule assms(3))
    also have "... = d u" using pbw_coeff_finite_coordinates[OF dfin, of "fst u" "snd u"] dU by simp
    finally show "c u = d u" .
  qed
  show ?thesis using cT dU cd by simp
qed

lemma finite_normal_sum_in_weyl:
  "finite S \<Longrightarrow> finite_normal_sum S c \<in> weyl_algebra"
proof (induction S rule: finite_induct)
  case empty show ?case by (simp add: weyl_algebra_def zero_fun_def[symmetric])
next
  case (insert u S)
  have left: "(\<lambda>p. smult (c u) (normal_monomial (fst u) (snd u) p)) \<in> weyl_algebra"
    using normal_monomial_in_weyl[of "fst u" "snd u"]
    unfolding weyl_algebra_def by (rule op_adjoin_smult)
  have "(\<lambda>p. smult (c u) (normal_monomial (fst u) (snd u) p)) + finite_normal_sum S c \<in> weyl_algebra"
    using left insert.IH unfolding weyl_algebra_def by (rule op_adjoin.add)
  then show ?case by (simp only: finite_normal_sum_insert[OF insert.hyps])
qed

section \<open>Exact Normal Order\<close>

lemma operator_sum_apply:
  fixes f :: "'i \<Rightarrow> 'x \<Rightarrow> 'a::comm_monoid_add"
  shows "(\<Sum>i\<in>S. f i) x = (\<Sum>i\<in>S. f i x)"
  by (induction S rule: infinite_finite_induct) simp_all

lemma nat_desc_factorial_cast_falling_coeff:
  "(of_nat (nat_desc_factorial n k) :: 'a::field) = falling_coeff n k"
proof -
  have h: "smult (of_nat (nat_desc_factorial n k)) ([:0, 1:] ^ (n-k) :: 'a poly) =
      smult (falling_coeff n k) ([:0, 1:] ^ (n-k))"
  proof -
    have "smult (of_nat (nat_desc_factorial n k)) ([:0, 1:] ^ (n-k) :: 'a poly) =
        (pderiv ^^ k) ([:0, 1:] ^ n)"
      by (rule derivative_X_power_desc_factorial[symmetric])
    also have "\<dots> = smult (falling_coeff n k) ([:0, 1:] ^ (n-k))"
      by (rule derivative_X_power_falling)
    finally show ?thesis .
  qed
  from arg_cong[OF h, of "\<lambda>p. coeff p (n-k)"]
  show ?thesis by (simp add: coeff_X_power_local)
qed

lemma y_power_comp_x_power:
  "op_comp (y_op ^^ j) (x_op ^^ i) =
    (\<Sum>k\<le>min i j. (\<lambda>p. smult (of_nat ((j choose k) * nat_desc_factorial i k))
      (normal_monomial (i-k) (j-k) p)))"
  by (rule ext)
     (simp add: op_comp_def y_op_def x_op_power_apply normal_monomial_apply
         higher_pderiv_mul_X_power operator_sum_apply)


lemma normal_monomial_mul:
  "op_comp (normal_monomial a b) (normal_monomial c d) =
    (\<Sum>k\<le>min c b. (\<lambda>p. smult (of_nat ((b choose k) * nat_desc_factorial c k))
      (normal_monomial (a+c-k) (b+d-k) p)))"
proof (rule ext)
  fix p :: "'a poly"
  have step_term: "[:0, 1:] ^ a *
      smult (of_nat ((b choose k) * nat_desc_factorial c k))
        ([:0, 1:] ^ (c-k) * (pderiv ^^ (b-k)) ((pderiv ^^ d) p)) =
      smult (of_nat ((b choose k) * nat_desc_factorial c k))
        ([:0, 1:] ^ (a+c-k) * (pderiv ^^ (b+d-k)) p)"
    if "k \<le> min c b" for k
  proof -
    have ex: "a + (c-k) = a+c-k" and ey: "(b-k)+d = b+d-k"
      using that by arith+
    have deriv: "(pderiv ^^ (b-k)) ((pderiv ^^ d) p) = (pderiv ^^ (b+d-k)) p"
    proof -
      have "(pderiv ^^ (b-k)) ((pderiv ^^ d) p) = (pderiv ^^ ((b-k)+d)) p"
        by (simp only: funpow_add comp_apply)
      then show ?thesis by (simp only: ey)
    qed
    show ?thesis
      by (simp only: deriv normal_monomial_apply mult_smult_right mult.assoc[symmetric]
          power_add[symmetric] ex)
  qed
  show "op_comp (normal_monomial a b) (normal_monomial c d) p =
      (\<Sum>k\<le>min c b. (\<lambda>p. smult (of_nat ((b choose k) * nat_desc_factorial c k))
        (normal_monomial (a+c-k) (b+d-k) p))) p"
    by (simp only: op_comp_def normal_monomial_apply higher_pderiv_mul_X_power
          sum_distrib_left operator_sum_apply)
       (intro sum.cong refl; rule step_term; simp)
qed

lemma normal_monomial_mul_apply:
  "normal_monomial a b (normal_monomial c d p) =
    (\<Sum>k\<le>min c b. smult (of_nat ((b choose k) * nat_desc_factorial c k))
      (normal_monomial (a+c-k) (b+d-k) p))"
proof -
  note h = normal_monomial_mul[of a b c d]
  have "op_comp (normal_monomial a b) (normal_monomial c d) p =
    (\<Sum>k\<le>min c b. (\<lambda>p. smult (of_nat ((b choose k) * nat_desc_factorial c k))
      (normal_monomial (a+c-k) (b+d-k) p))) p"
    by (rule fun_cong[OF h])
  then show ?thesis by (simp only: op_comp_def operator_sum_apply)
qed

lemma smult_polynomial_sum:
  "smult c (\<Sum>i\<in>S. f i) = (\<Sum>i\<in>S. smult c (f i))"
  by (fact Missing_Polynomial.smult_sum2)

lemma normal_monomial_sum:
  "normal_monomial a b (\<Sum>i\<in>S. f i) = (\<Sum>i\<in>S. normal_monomial a b (f i))"
  by (rule poly_linear_sum[OF normal_monomial_linear])

lemma normal_monomial_smult:
  "normal_monomial a b (smult c p) = smult c (normal_monomial a b p)"
  using normal_monomial_linear unfolding poly_linear_def by blast

lemma finite_normal_sum_mul:
  assumes "finite S" "finite T"
  shows "op_comp (finite_normal_sum S c) (finite_normal_sum T d) =
    (\<Sum>u\<in>S. \<Sum>v\<in>T. \<Sum>k\<le>min (fst v) (snd u).
      (\<lambda>p. smult (c u * d v * of_nat ((snd u choose k) * nat_desc_factorial (fst v) k))
        (normal_monomial (fst u+fst v-k) (snd u+snd v-k) p)))"
  by (rule ext)
     (simp only: finite_normal_sum_def op_comp_def operator_sum_apply normal_monomial_sum
        normal_monomial_smult smult_polynomial_sum normal_monomial_mul_apply smult_smult mult.assoc)

end
