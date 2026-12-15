theory Fourier_Weyl_Automorphism
  imports Weyl_PBW_Core "HOL-Library.Poly_Mapping" Bivariate_Weighted_Symbols
    Abstract_Weyl_Faithfulness Weyl_Symbol_Contractions
begin

hide_const (open) More_Modules.ideal Coset.order

text \<open>Abstract Weyl faithfulness, Fourier operator lift, algebra automorphism, grade
mass invariance, generation transport, and diagonal Fourier symbols.\<close>

section \<open>Fourier Operator\<close>

definition fourier_summand :: "'a::field poly_operator \<Rightarrow> nat\<times>nat \<Rightarrow> 'a poly_operator" where
  "fourier_summand T u = (\<lambda>p. smult (pbw_coeff T (fst u) (snd u))
    (smult ((-1)^(snd u)) (op_comp (y_op ^^ fst u) (x_op ^^ snd u) p)))"

definition fourier_summand_support :: "'a::field poly_operator \<Rightarrow> (nat\<times>nat) set" where
  "fourier_summand_support T = {u. fourier_summand T u \<noteq> 0}"

definition fourier_op :: "'a::field poly_operator \<Rightarrow> 'a poly_operator" where
  "fourier_op T = (if finite (fourier_summand_support T)
    then (\<Sum>u\<in>fourier_summand_support T. fourier_summand T u) else 0)"

lemma fourier_infinite_support:
  "\<not> finite (fourier_summand_support T) \<Longrightarrow> fourier_op T=0"
  by (simp add: fourier_op_def)

lemma fourier_actual_support_sum:
  "fourier_op T = (\<Sum>u\<in>fourier_summand_support T. fourier_summand T u)"
  by (cases "finite (fourier_summand_support T)") (simp_all add: fourier_op_def)

lemma fourier_weyl_power:
  "T\<in>weyl_algebra \<Longrightarrow> (T ^^ n)\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_power; assumption)
lemma fourier_weyl_comp:
  "T\<in>weyl_algebra \<Longrightarrow> U\<in>weyl_algebra \<Longrightarrow> op_comp T U\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin.comp; assumption)
lemma fourier_weyl_scale:
  "T\<in>weyl_algebra \<Longrightarrow> (\<lambda>p. smult c (T p))\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_smult; assumption)
lemma fourier_weyl_sum:
  "(\<And>u. u\<in>S \<Longrightarrow> f u\<in>weyl_algebra) \<Longrightarrow> (\<Sum>u\<in>S. f u)\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_sum; assumption)

lemma fourier_summand_in_weyl:
  "fourier_summand T u\<in>(weyl_algebra :: 'a::field poly_operator set)"
  unfolding fourier_summand_def
  by (intro fourier_weyl_scale fourier_weyl_comp fourier_weyl_power) simp_all

lemma fourier_all_operators_in_weyl:
  "fourier_op T\<in>(weyl_algebra :: 'a::field poly_operator set)"
  unfolding fourier_actual_support_sum
  by (rule fourier_weyl_sum) (rule fourier_summand_in_weyl)

lemma fourier_all_operators_linear:
  "poly_linear (fourier_op T)"
  by (rule weyl_linear[OF fourier_all_operators_in_weyl])

lemma fourier_mem_A1:
  fixes T :: "'a::field_char_0 poly_operator"
  assumes "T\<in>weyl_algebra"
  shows "fourier_op T\<in>weyl_algebra"
  by (rule fourier_all_operators_in_weyl)

lemma fourier_eq_finitePBWSum:
  fixes T :: "'a::field_char_0 poly_operator" and c :: "(nat\<times>nat,'a) poly_mapping"
  assumes hT: "T\<in>weyl_algebra"
    and hc: "finite_normal_sum (Poly_Mapping.keys c) (Poly_Mapping.lookup c)=T"
  shows "fourier_op T = (\<Sum>u\<in>Poly_Mapping.keys c. (\<lambda>p.
    smult (Poly_Mapping.lookup c u)
      (smult ((-1)^(snd u)) (op_comp (y_op ^^ fst u) (x_op ^^ snd u) p))))"
proof -
  have coeff: "pbw_coeff T (fst u) (snd u)=Poly_Mapping.lookup c u" for u
    by (simp add: hc[symmetric] pbw_coeff_finite_normal_sum Poly_Mapping.in_keys_iff)
  have sub: "fourier_summand_support T \<subseteq> Poly_Mapping.keys c"
    by (auto simp: fourier_summand_support_def fourier_summand_def coeff Poly_Mapping.in_keys_iff)
  have sums: "(\<Sum>u\<in>Poly_Mapping.keys c. fourier_summand T u) =
    (\<Sum>u\<in>fourier_summand_support T. fourier_summand T u)"
    by (rule sum.mono_neutral_right[OF Poly_Mapping.finite_keys sub])
      (auto simp: fourier_summand_support_def)
  have "fourier_op T = (\<Sum>u\<in>Poly_Mapping.keys c. fourier_summand T u)"
    by (simp only: fourier_actual_support_sum sums)
  also have "... = (\<Sum>u\<in>Poly_Mapping.keys c. (\<lambda>p.
    smult (Poly_Mapping.lookup c u)
      (smult ((-1)^(snd u)) (op_comp (y_op ^^ fst u) (x_op ^^ snd u) p))))"
    by (rule sum.cong) (simp_all only: fourier_summand_def coeff)
  finally show ?thesis .
qed

lemma fourier_zero [simp]: "fourier_op (0::'a::field poly_operator)=0"
proof -
  have summand_zero: "fourier_summand (0::'a poly_operator) u=0" for u
    by (rule ext) (simp add: fourier_summand_def pbw_coeff_def)
  show ?thesis by (simp add: fourier_op_def fourier_summand_support_def summand_zero)
qed

lemma fourier_normal_monomial:
  "fourier_op (normal_monomial i j :: 'a::field_char_0 poly_operator) =
    (\<lambda>p. smult ((-1)^j) (op_comp (y_op ^^ i) (x_op ^^ j) p))"
proof -
  let ?c = "Poly_Mapping.single (i,j) (1::'a)"
  have rep:
    "finite_normal_sum (Poly_Mapping.keys ?c) (Poly_Mapping.lookup ?c) = normal_monomial i j"
    by (rule ext) (simp add: finite_normal_sum_def Poly_Mapping.lookup_single when_def)
  note h = fourier_eq_finitePBWSum[OF normal_monomial_in_weyl rep]
  show ?thesis using h by (simp add: Poly_Mapping.lookup_single when_def)
qed

section \<open>Fourier Monomial Symbols\<close>

lemma fourier_pbw_coeff_sum:
  fixes f :: "'b \<Rightarrow> 'a::field poly_operator"
  shows "pbw_coeff (\<Sum>u\<in>S. f u) i j = (\<Sum>u\<in>S. pbw_coeff (f u) i j)"
proof -
  have z: "pbw_coeff (0::'a::field poly_operator) i j = 0" for i j
    by (simp add: pbw_coeff_def coeff_poly_def)
  show ?thesis
  proof (induction S rule: infinite_finite_induct)
    case (infinite A)
    show ?case by (simp only: sum.infinite[OF infinite] z)
  next
    case empty
    show ?case by (simp only: sum.empty z)
  next
    case (insert x F)
    show ?case by (simp only: sum.insert[OF insert.hyps] pbw_coeff_add insert.IH)
  qed
qed

lemma symbol_concreteNormalMonomial:
  "pbw_symbol (op_comp (x_op ^^ i) (y_op ^^ j) :: 'a::field_char_0 poly_operator) =
    biv_monom 1 i j"
  by (simp only: normal_monomial_def[symmetric] pbw_symbol_normal_monomial)

lemma fourier_antinormal_in_weyl:
  "op_comp (y_op ^^ i) (x_op ^^ j) \<in> (weyl_algebra :: 'a::field poly_operator set)"
  unfolding weyl_algebra_def
  by (intro op_adjoin.comp op_adjoin_power) (simp_all add: weyl_algebra_def[symmetric])

lemma symbol_concreteAntiNormalMonomial:
  "pbw_symbol (op_comp (y_op ^^ i) (x_op ^^ j) :: 'a::field_char_0 poly_operator) =
    (\<Sum>k\<le>min j i. biv_monom (of_nat ((i choose k) * nat_desc_factorial j k)) (j-k) (i-k))"
proof (rule biv_eqI)
  fix a b
  show "biv_coeff (pbw_symbol (op_comp (y_op ^^ i) (x_op ^^ j) :: 'a poly_operator)) a b =
    biv_coeff (\<Sum>k\<le>min j i. biv_monom (of_nat ((i choose k) * nat_desc_factorial j k)) (j-k) (i-k)) a b"
    by (subst weyl_symbol_coeff[OF fourier_antinormal_in_weyl];
        simp only: y_power_comp_x_power fourier_pbw_coeff_sum pbw_coeff_smult
        pbw_coeff_normal_monomial biv_coeff_sum biv_coeff_monom)
       (intro sum.cong refl; auto)
qed

lemma grade_symbol_concreteAntiNormalMonomial:
  assumes "e \<in> biv_support (pbw_symbol (op_comp (y_op ^^ i) (x_op ^^ j) :: 'a::field_char_0 poly_operator))"
  shows "pair_grade e = int j - int i"
proof -
  have nz: "(\<Sum>k\<le>min j i. biv_coeff
      (biv_monom (of_nat ((i choose k) * nat_desc_factorial j k)::'a) (j-k) (i-k)) (fst e) (snd e)) \<noteq> 0"
    using assms by (simp add: biv_support_def symbol_concreteAntiNormalMonomial biv_coeff_sum)
  obtain k where hk: "k \<le> min j i" and hn:
    "biv_coeff (biv_monom (of_nat ((i choose k) * nat_desc_factorial j k)::'a) (j-k) (i-k)) (fst e) (snd e) \<noteq> 0"
    using sum.not_neutral_contains_not_neutral[OF nz] by auto
  have ij: "fst e = j-k" "snd e = i-k" using hn by (auto split: if_splits)
  have kj: "k \<le> j" and ki: "k \<le> i" using hk by auto
  show ?thesis by (simp add: pair_grade_def ij of_nat_diff[OF kj] of_nat_diff[OF ki])
qed

section \<open>Fourier Free Lift\<close>

definition fourier_generators :: "bool \<Rightarrow> 'k::field poly_operator" where
  "fourier_generators b = (if b then -x_op else y_op)"

lemma fourier_generators_in_weyl:
  "fourier_generators b \<in> (weyl_algebra :: 'k::field poly_operator set)"
proof -
  have neg: "-x_op \<in> (weyl_algebra :: 'k poly_operator set)"
    using op_adjoin.diff[OF op_adjoin_zero weyl_x[unfolded weyl_algebra_def]]
    by (simp add: weyl_algebra_def)
  show ?thesis by (simp add: fourier_generators_def neg)
qed

lemma fourier_free_evaluation:
  "free_word_evaluation (linear_operator_ring :: 'k::field poly_operator ring)
    op_scalar fourier_generators"
proof -
  have lin: "poly_linear (fourier_generators b :: 'k poly_operator)" for b
    by (rule weyl_linear[OF fourier_generators_in_weyl])
  show ?thesis unfolding free_word_evaluation_def free_word_evaluation_axioms_def
    using concrete_central_scalar_ring[where 'k='k] lin
    by (simp add: linear_operator_ring_def)
qed

definition evaluate_fourier_free :: "'k::field weyl_free \<Rightarrow> 'k poly_operator" where
  "evaluate_fourier_free = universal_free_eval linear_operator_ring op_scalar fourier_generators"

lemma evaluate_fourier_free_ring_hom:
  "evaluate_fourier_free \<in> ring_hom (free_ring :: 'k::field weyl_free ring) linear_operator_ring"
  unfolding evaluate_fourier_free_def
  by (rule free_word_evaluation.free_eval_ring_hom[OF fourier_free_evaluation])
lemma evaluate_fourier_free_ring_hom_ring:
  "ring_hom_ring (free_ring :: 'k::field weyl_free ring) linear_operator_ring evaluate_fourier_free"
  unfolding evaluate_fourier_free_def
  by (rule free_word_evaluation.free_eval_ring_hom_ring[OF fourier_free_evaluation])
lemma evaluate_fourier_free_zero [simp]: "evaluate_fourier_free 0 = 0"
  unfolding evaluate_fourier_free_def
  using free_word_evaluation.free_eval_zero[OF fourier_free_evaluation]
  by (simp only: linear_operator_ring_def ring_record_simps)
lemma evaluate_fourier_free_add:
  "evaluate_fourier_free (f+g) = evaluate_fourier_free f + evaluate_fourier_free g"
  unfolding evaluate_fourier_free_def
  using free_word_evaluation.free_eval_add[OF fourier_free_evaluation, of f g]
  by (simp only: linear_operator_ring_def ring_record_simps)
lemma evaluate_fourier_free_mult:
  "evaluate_fourier_free (f*g) = op_comp (evaluate_fourier_free f) (evaluate_fourier_free g)"
  unfolding evaluate_fourier_free_def
  using free_word_evaluation.free_eval_mult[OF fourier_free_evaluation, of f g]
  by (simp only: linear_operator_ring_def ring_record_simps)
lemma evaluate_fourier_free_scalar [simp]: "evaluate_fourier_free (free_scalar c) = op_scalar c"
  unfolding evaluate_fourier_free_def
  by (rule free_word_evaluation.free_eval_scalar[OF fourier_free_evaluation])
lemma evaluate_fourier_free_one [simp]: "evaluate_fourier_free 1 = id"
  using evaluate_fourier_free_scalar[of 1] by simp
lemma evaluate_fourier_free_X [simp]: "evaluate_fourier_free free_X = y_op"
  unfolding evaluate_fourier_free_def
  using free_word_evaluation.free_eval_X[OF fourier_free_evaluation]
  by (simp only: fourier_generators_def if_False)
lemma evaluate_fourier_free_Y [simp]: "evaluate_fourier_free free_Y = -x_op"
  unfolding evaluate_fourier_free_def
  using free_word_evaluation.free_eval_Y[OF fourier_free_evaluation]
  by (simp only: fourier_generators_def if_True)
lemma evaluate_fourier_free_unique:
  assumes hom: "h \<in> ring_hom (free_ring :: 'k::field weyl_free ring) linear_operator_ring"
    and scalars: "\<And>c. h (free_scalar c) = op_scalar c"
    and hx: "h free_X = y_op" and hy: "h free_Y = -x_op"
  shows "h = evaluate_fourier_free"
  unfolding evaluate_fourier_free_def
  by (rule free_word_evaluation.free_eval_unique[OF fourier_free_evaluation hom scalars])
     (simp_all only: fourier_generators_def hx hy if_True if_False)

lemma evaluate_fourier_free_minus:
  "evaluate_fourier_free (-f) = -evaluate_fourier_free f"
proof -
  have "evaluate_fourier_free f + evaluate_fourier_free (-f) = 0"
    using evaluate_fourier_free_add[of f "-f"] by simp
  then show ?thesis by (metis add_eq_0_iff)
qed
lemma evaluate_fourier_free_diff:
  "evaluate_fourier_free (f-g) = evaluate_fourier_free f - evaluate_fourier_free g"
  by (simp only: diff_conv_add_uminus evaluate_fourier_free_add evaluate_fourier_free_minus)

lemma fourier_word_list_in_weyl:
  "universal_word_list linear_operator_ring fourier_generators bs \<in>
    (weyl_algebra :: 'k::field poly_operator set)"
proof (induction bs)
  case Nil show ?case
    by (simp only: universal_word_list.simps linear_operator_ring_def ring_record_simps
        weyl_algebra_def op_adjoin_id)
next
  case (Cons b bs)
  have mult: "monoid.mult (linear_operator_ring :: 'k poly_operator ring) = op_comp"
    by (simp only: linear_operator_ring_def ring_record_simps)
  show ?case unfolding universal_word_list.simps mult weyl_algebra_def
    by (rule op_adjoin.comp[OF fourier_generators_in_weyl[unfolded weyl_algebra_def]
          Cons.IH[unfolded weyl_algebra_def]])
qed
lemma fourier_word_in_weyl:
  "universal_word linear_operator_ring fourier_generators w \<in>
    (weyl_algebra :: 'k::field poly_operator set)"
  by (cases w) (simp only: universal_word_def weyl_word.case fourier_word_list_in_weyl)
lemma evaluate_fourier_free_in_weyl:
  "evaluate_fourier_free f \<in> (weyl_algebra :: 'k::field poly_operator set)"
proof (induction f rule: free_induct)
  case zero show ?case by (simp only: evaluate_fourier_free_zero weyl_algebra_def op_adjoin_zero)
next
  case (add f g)
  show ?case unfolding evaluate_fourier_free_add weyl_algebra_def
    by (rule op_adjoin.add[OF add.IH[unfolded weyl_algebra_def]])
next
  case (single w c)
  have eq: "evaluate_fourier_free (Poly_Mapping.single w c) =
    op_comp (op_scalar c) (universal_word linear_operator_ring fourier_generators w)"
    unfolding evaluate_fourier_free_def
    using free_word_evaluation.free_eval_single[OF fourier_free_evaluation, of w c]
    by (simp only: linear_operator_ring_def ring_record_simps)
  show ?case unfolding eq weyl_algebra_def
    by (rule op_adjoin.comp[OF op_adjoin.scalar fourier_word_in_weyl[unfolded weyl_algebra_def]])
qed

lemma evaluateFourierFree_relation:
  "evaluate_fourier_free (weyl_relation :: 'k::field weyl_free) = 0"
  unfolding weyl_relation_def
  by (simp only: evaluate_fourier_free_diff evaluate_fourier_free_mult
      evaluate_fourier_free_X evaluate_fourier_free_Y evaluate_fourier_free_one;
      rule ext; simp add: op_comp_def x_op_def y_op_def pderiv_mult pderiv_pCons pderiv_minus algebra_simps)

lemma fourier_relation_ideal_subset_kernel:
  "(weyl_relation_ideal :: 'k::field weyl_free set) \<subseteq>
    a_kernel free_ring linear_operator_ring evaluate_fourier_free"
proof -
  have ki:
    "ideal (a_kernel (free_ring :: 'k weyl_free ring) linear_operator_ring evaluate_fourier_free) free_ring"
    by (rule ring_hom_ring.kernel_is_ideal[OF evaluate_fourier_free_ring_hom_ring])
  show ?thesis unfolding weyl_relation_ideal_def
    by (rule ring.genideal_minimal[OF free_ring_is_ring ki])
       (simp add: a_kernel_def' linear_operator_ring_def evaluateFourierFree_relation)
qed
lemma evaluateFourierFree_zero_on_relationIdeal:
  "f \<in> (weyl_relation_ideal :: 'k::field weyl_free set) \<Longrightarrow> evaluate_fourier_free f = 0"
  using fourier_relation_ideal_subset_kernel[where 'k='k]
  by (auto simp: a_kernel_def' linear_operator_ring_def)

definition fourier_abstract_to_concrete :: "'k::field weyl_free set \<Rightarrow> 'k poly_operator" where
  "fourier_abstract_to_concrete = ideal_quotient_lift evaluate_fourier_free"

lemma fourier_contained_ideal_quotient:
  "contained_ideal_quotient (free_ring :: 'k::field weyl_free ring)
    linear_operator_ring evaluate_fourier_free weyl_relation_ideal"
  unfolding contained_ideal_quotient_def contained_ideal_quotient_axioms_def
  using evaluate_fourier_free_ring_hom_ring weyl_relation_ideal_is_ideal
    fourier_relation_ideal_subset_kernel by blast
lemma fourierAbstractToConcrete_mk:
  "fourier_abstract_to_concrete (abstract_mk f) = evaluate_fourier_free f"
  unfolding fourier_abstract_to_concrete_def abstract_mk_def
  by (rule contained_ideal_quotient.quotient_lift_mk[OF fourier_contained_ideal_quotient]) simp
lemma fourier_abstract_to_concrete_ring_hom:
  "fourier_abstract_to_concrete \<in> ring_hom (abstract_weyl_ring :: 'k::field weyl_free set ring) linear_operator_ring"
  unfolding fourier_abstract_to_concrete_def abstract_weyl_ring_def
  by (rule contained_ideal_quotient.quotient_lift_ring_hom[OF fourier_contained_ideal_quotient])
lemma fourierAbstractToConcrete_abstractX:
  "fourier_abstract_to_concrete (abstract_X :: 'k::field weyl_free set) = y_op"
  by (simp add: abstract_X_def fourierAbstractToConcrete_mk)
lemma fourierAbstractToConcrete_abstractY:
  "fourier_abstract_to_concrete (abstract_Y :: 'k::field weyl_free set) = -x_op"
  by (simp add: abstract_Y_def fourierAbstractToConcrete_mk)
lemma fourier_abstract_to_concrete_scalar:
  "fourier_abstract_to_concrete (abstract_scalar c) = op_scalar c"
  by (simp add: abstract_scalar_def fourierAbstractToConcrete_mk)
lemma fourier_abstract_to_concrete_in_weyl:
  "C \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring) \<Longrightarrow>
    fourier_abstract_to_concrete C \<in> weyl_algebra"
  using abstract_representative[of C] evaluate_fourier_free_in_weyl
  by (metis fourierAbstractToConcrete_mk)

lemma fourier_abstract_to_concrete_unique:
  assumes agrees: "\<And>f. g (abstract_mk f) = evaluate_fourier_free f"
    and carrier: "C \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  shows "g C = fourier_abstract_to_concrete C"
  unfolding fourier_abstract_to_concrete_def
  by (rule contained_ideal_quotient.quotient_lift_unique[OF fourier_contained_ideal_quotient])
     (use agrees carrier in \<open>auto simp: abstract_mk_def abstract_weyl_ring_def\<close>)

section \<open>Abstract Faithfulness\<close>

text \<open>The concrete carrier ring and forward homomorphism need only a
field. Characteristic zero begins below, at prescribed PBW recovery.\<close>

definition weyl_operator_ring :: "'k::field poly_operator ring" where
  "weyl_operator_ring = linear_operator_ring \<lparr>carrier := weyl_algebra\<rparr>"

lemma weyl_operator_ring_simps [simp]:
  "carrier weyl_operator_ring = weyl_algebra"
  "monoid.mult weyl_operator_ring = op_comp"
  "monoid.one weyl_operator_ring = id"
  "ring.zero weyl_operator_ring = 0"
  "ring.add weyl_operator_ring = (+)"
  by (simp_all add: weyl_operator_ring_def linear_operator_ring_def)

lemma weyl_operator_ring_is_ring:
  "ring (weyl_operator_ring :: 'k::field poly_operator ring)"
proof -
  interpret E: ring_hom_ring "(abstract_weyl_ring :: 'k weyl_free set ring)"
    linear_operator_ring abstract_to_concrete
    by (rule ring_hom_ringI2[OF abstract_weyl_ring_is_ring linear_operator_ring_is_ring
      abstract_to_concrete_ring_hom])
  show ?thesis using E.img_is_ring
    by (simp only: abstract_to_concrete_image weyl_operator_ring_def)
qed

lemma abstract_to_concrete_weyl_ring_hom:
  "abstract_to_concrete \<in> ring_hom (abstract_weyl_ring :: 'k::field weyl_free set ring)
    weyl_operator_ring"
  using abstract_to_concrete_ring_hom[where 'k='k] abstract_to_concrete_in_weyl[where 'k='k]
  by (auto simp add: ring_hom_def weyl_operator_ring_def)

context
  fixes K :: "'k::field_char_0 itself"
begin

interpretation A: abstract_normal_arithmetic K .
abbreviation Q :: "'k weyl_free set ring" where "Q \<equiv> abstract_weyl_ring"

lemma abstract_to_concrete_zero_imp_zero:
  assumes z: "z \<in> carrier Q" and hz: "abstract_to_concrete z = 0"
  shows "z = ring.zero Q"
proof -
  obtain c where fin: "finite {u. c u \<noteq> 0}" and rep: "abstract_normal_ordered_sum c = z"
    using A.abstract_exists_finite_coordinates[OF z] by blast
  have image: "finite_normal_sum {u. c u \<noteq> 0} c = (0 :: 'k poly_operator)"
    using A.abstract_evaluation_normal_ordered_sum[OF fin] rep hz by metis
  have fin0: "finite {u :: nat \<times> nat. (0 :: 'k) \<noteq> 0}" by simp
  have coeff0: "c = (\<lambda>_. 0)"
    by (rule finite_coordinates_unique[OF fin fin0])
       (simp only: finite_normal_sum_zero image)
  show ?thesis using rep
    by (simp only: coeff0 abstract_normal_ordered_sum_def A.abstract_normal_sum_zero)
qed

lemma abstract_to_concrete_injective:
  "inj_on abstract_to_concrete (carrier Q)"
proof (rule inj_onI)
  fix z w
  assume z: "z \<in> carrier Q" and w: "w \<in> carrier Q"
    and eq: "abstract_to_concrete z = abstract_to_concrete w"
  obtain c where cfin: "finite {u. c u \<noteq> 0}" and cz: "abstract_normal_ordered_sum c = z"
    using A.abstract_exists_finite_coordinates[OF z] by blast
  obtain d where dfin: "finite {u. d u \<noteq> 0}" and dw: "abstract_normal_ordered_sum d = w"
    using A.abstract_exists_finite_coordinates[OF w] by blast
  have image_eq: "finite_normal_sum {u. c u \<noteq> 0} c =
    (finite_normal_sum {u. d u \<noteq> 0} d :: 'k poly_operator)"
    using A.abstract_evaluation_normal_ordered_sum[OF cfin]
      A.abstract_evaluation_normal_ordered_sum[OF dfin] cz dw eq by metis
  have "c = d" by (rule finite_coordinates_unique[OF cfin dfin image_eq])
  then show "z = w" using cz dw by simp
qed

lemma abstract_to_concrete_bijective:
  "bij_betw abstract_to_concrete (carrier Q) (weyl_algebra :: 'k poly_operator set)"
  unfolding bij_betw_def
  by (rule conjI[OF abstract_to_concrete_injective abstract_to_concrete_image])

lemma abstract_to_concrete_ring_iso:
  "abstract_to_concrete \<in> ring_iso Q (weyl_operator_ring :: 'k poly_operator ring)"
  by (simp only: ring_iso_def mem_Collect_eq weyl_operator_ring_simps
    abstract_to_concrete_weyl_ring_hom abstract_to_concrete_bijective simp_thms)

end

definition concrete_to_abstract :: "'k::field_char_0 poly_operator \<Rightarrow> 'k weyl_free set" where
  "concrete_to_abstract = inv_into (carrier abstract_weyl_ring) abstract_to_concrete"

lemma concrete_to_abstract_closed:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "concrete_to_abstract T \<in> carrier abstract_weyl_ring"
  unfolding concrete_to_abstract_def
  by (rule inv_into_into) (simp only: abstract_to_concrete_image assms)

lemma concrete_to_abstract_inverse:
  assumes "z \<in> carrier (abstract_weyl_ring :: 'k::field_char_0 weyl_free set ring)"
  shows "concrete_to_abstract (abstract_to_concrete z) = z"
  unfolding concrete_to_abstract_def
  by (rule inv_into_f_f[OF abstract_to_concrete_injective assms])

lemma abstract_to_concrete_inverse:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "abstract_to_concrete (concrete_to_abstract T) = T"
  unfolding concrete_to_abstract_def
  by (rule f_inv_into_f) (simp only: abstract_to_concrete_image assms)

lemma concrete_to_abstract_ring_iso:
  "concrete_to_abstract \<in> ring_iso (weyl_operator_ring :: 'k::field_char_0 poly_operator ring)
    abstract_weyl_ring"
  unfolding concrete_to_abstract_def
  by (rule ring_iso_set_sym[OF abstract_weyl_ring_is_ring abstract_to_concrete_ring_iso])
lemma concrete_to_abstract_ring_hom:
  "concrete_to_abstract \<in> ring_hom (weyl_operator_ring :: 'k::field_char_0 poly_operator ring)
    abstract_weyl_ring"
  using concrete_to_abstract_ring_iso[where 'k='k] by (auto simp only: ring_iso_def mem_Collect_eq)

lemma concrete_to_abstract_X:
  "concrete_to_abstract x_op = (abstract_X :: 'k::field_char_0 weyl_free set)"
  using concrete_to_abstract_inverse[OF quotient_X_closed, where 'k='k]
  by (simp only: abstract_to_concrete_X)
lemma concrete_to_abstract_Y:
  "concrete_to_abstract y_op = (abstract_Y :: 'k::field_char_0 weyl_free set)"
  using concrete_to_abstract_inverse[OF quotient_Y_closed, where 'k='k]
  by (simp only: abstract_to_concrete_Y)
lemma concrete_to_abstract_scalar:
  "concrete_to_abstract (op_scalar c) = (abstract_scalar c :: 'k::field_char_0 weyl_free set)"
  using concrete_to_abstract_inverse[OF quotient_scalar_closed, of c]
  by (simp only: abstract_to_concrete_scalar)
lemma concrete_to_abstract_normal_monomial:
  "concrete_to_abstract (normal_monomial i j) =
    (abstract_normal_monomial i j :: 'k::field_char_0 weyl_free set)"
  using concrete_to_abstract_inverse[OF abstract_normal_arithmetic.abstract_normal_monomial_closed,
    where 'k='k, of i j]
  by (simp only: abstract_normal_arithmetic.abstract_evaluation_normal_monomial)
lemma concrete_to_abstract_normal_ordered_sum:
  assumes "finite {u. c u \<noteq> 0}"
  shows "concrete_to_abstract (finite_normal_sum {u. c u \<noteq> 0} c) =
    (abstract_normal_ordered_sum c :: 'k::field_char_0 weyl_free set)"
proof -
  have closed: "abstract_normal_ordered_sum c \<in> carrier abstract_weyl_ring"
    unfolding abstract_normal_ordered_sum_def
    by (rule abstract_normal_arithmetic.abstract_normal_sum_closed)
  show ?thesis using concrete_to_abstract_inverse[OF closed]
    by (simp only: abstract_normal_arithmetic.abstract_evaluation_normal_ordered_sum[OF assms])
qed

section \<open>Fourier Algebra Hom\<close>

definition fourier_alg_hom :: "'k::field_char_0 poly_operator \<Rightarrow> 'k poly_operator" where
  "fourier_alg_hom T = fourier_abstract_to_concrete (concrete_to_abstract T)"

lemma fourier_alg_hom_closed:
  "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set) \<Longrightarrow> fourier_alg_hom T \<in> weyl_algebra"
  unfolding fourier_alg_hom_def
  by (intro fourier_abstract_to_concrete_in_weyl concrete_to_abstract_closed)
lemma fourier_alg_hom_linear_ring_hom:
  "fourier_alg_hom \<in> ring_hom (weyl_operator_ring :: 'k::field_char_0 poly_operator ring) linear_operator_ring"
  using ring_hom_trans[OF concrete_to_abstract_ring_hom fourier_abstract_to_concrete_ring_hom]
  by (simp only: fourier_alg_hom_def[abs_def] comp_def)
lemma fourier_alg_hom_ring_hom:
  "fourier_alg_hom \<in> ring_hom (weyl_operator_ring :: 'k::field_char_0 poly_operator ring) weyl_operator_ring"
  using fourier_alg_hom_linear_ring_hom[where 'k='k] fourier_alg_hom_closed[where 'k='k]
  by (auto simp add: ring_hom_def weyl_operator_ring_def)
lemma fourier_alg_hom_scalar:
  "fourier_alg_hom (op_scalar c) = op_scalar c"
  by (simp only: fourier_alg_hom_def concrete_to_abstract_scalar
      fourier_abstract_to_concrete_scalar)
lemma fourier_alg_hom_add:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
  shows "fourier_alg_hom (T+U) = fourier_alg_hom T + fourier_alg_hom U"
  using ring_hom_add[OF fourier_alg_hom_ring_hom, of T U] assms
  by (simp only: weyl_operator_ring_simps; blast)
lemma fourier_alg_hom_comp:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
  shows "fourier_alg_hom (op_comp T U) = op_comp (fourier_alg_hom T) (fourier_alg_hom U)"
  using ring_hom_mult[OF fourier_alg_hom_ring_hom, of T U] assms
  by (simp only: weyl_operator_ring_simps; blast)
lemma fourier_alg_hom_id [simp]: "fourier_alg_hom id = id"
  using fourier_alg_hom_scalar[of 1] by (simp only: free_op_scalar_one)
lemma fourier_alg_hom_zero [simp]: "fourier_alg_hom 0 = 0"
  using fourier_alg_hom_scalar[of 0] by (simp only: free_op_scalar_zero)
lemma fourier_alg_hom_scale:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "fourier_alg_hom (\<lambda>p. smult c (T p)) = (\<lambda>p. smult c (fourier_alg_hom T p))"
proof -
  have sc: "op_scalar c \<in> (weyl_algebra :: 'k poly_operator set)"
    unfolding weyl_algebra_def by (rule op_adjoin.scalar)
  have eq: "fourier_alg_hom (op_comp (op_scalar c) T) = op_comp (op_scalar c) (fourier_alg_hom T)"
    by (simp only: fourier_alg_hom_comp[OF sc assms] fourier_alg_hom_scalar)
  show ?thesis using eq by (simp only: op_comp_def op_scalar_def)
qed
lemma fourier_alg_hom_power:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "fourier_alg_hom (T ^^ n) = (fourier_alg_hom T ^^ n)"
proof (induction n)
  case 0 show ?case by (simp only: funpow.simps fourier_alg_hom_id)
next
  case (Suc n)
  have p: "(T ^^ n) \<in> weyl_algebra" by (rule fourier_weyl_power[OF assms])
  show ?case using fourier_alg_hom_comp[OF assms p] Suc.IH
    by (simp only: funpow.simps op_comp_def comp_def)
qed

lemma fourierAlgHom_concreteX:
  "fourier_alg_hom (x_op :: 'k::field_char_0 poly_operator) = y_op"
  by (simp only: fourier_alg_hom_def concrete_to_abstract_X fourierAbstractToConcrete_abstractX)
lemma fourierAlgHom_concreteY:
  "fourier_alg_hom (y_op :: 'k::field_char_0 poly_operator) = -x_op"
  by (simp only: fourier_alg_hom_def concrete_to_abstract_Y fourierAbstractToConcrete_abstractY)

lemma fourier_linear_scaled_power:
  assumes "poly_linear (T :: 'k::field poly_operator)"
  shows "((\<lambda>p. smult c (T p)) ^^ n) = (\<lambda>p. smult (c^n) ((T ^^ n) p))"
proof (induction n)
  case 0 show ?case by (rule ext) simp
next
  case (Suc n)
  have lin: "T (smult d p) = smult d (T p)" for d p
    using assms by (auto simp: poly_linear_def)
  show ?case by (rule ext) (simp only: funpow.simps comp_apply Suc.IH lin smult_smult power_Suc)
qed
lemma fourier_neg_concreteX_pow:
  "((-x_op) ^^ j :: 'k::field poly_operator) = (\<lambda>p. smult ((-1)^j) ((x_op ^^ j) p))"
proof -
  have neg: "(-x_op :: 'k poly_operator) = (\<lambda>p. smult (-1) (x_op p))"
    by (rule ext) simp
  show ?thesis by (simp only: neg fourier_linear_scaled_power[OF poly_linear_x])
qed
lemma fourierAlgHom_normalMonomial:
  "fourier_alg_hom (op_comp (x_op ^^ i) (y_op ^^ j) :: 'k::field_char_0 poly_operator) =
    (\<lambda>p. smult ((-1)^j) (op_comp (y_op ^^ i) (x_op ^^ j) p))"
proof -
  have eq: "fourier_alg_hom (op_comp (x_op ^^ i) (y_op ^^ j) :: 'k poly_operator) =
    op_comp (y_op ^^ i) ((-x_op) ^^ j)"
    by (simp only: fourier_alg_hom_comp[OF fourier_weyl_power[OF weyl_x] fourier_weyl_power[OF weyl_y]]
      fourier_alg_hom_power[OF weyl_x] fourier_alg_hom_power[OF weyl_y]
      fourierAlgHom_concreteX fourierAlgHom_concreteY)
  have lin: "(y_op ^^ i) (smult c p) = smult c ((y_op ^^ i) p)" for c p
    using poly_linear_power[OF poly_linear_y, of i] by (auto simp: poly_linear_def)
  show ?thesis by (simp only: eq fourier_neg_concreteX_pow; rule ext; simp only: op_comp_def lin)
qed
lemma fourierAlgHom_map_neg:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "fourier_alg_hom (-T) = -fourier_alg_hom T"
proof -
  have neg: "-T = (\<lambda>p. smult (-1) (T p))" by (rule ext) simp
  show ?thesis by (simp only: neg fourier_alg_hom_scale[OF assms]; rule ext; simp)
qed
lemma fourier_neg_neg:
  assumes "T \<in> (weyl_algebra :: 'k::field poly_operator set)"
  shows "-(-T) = T"
  by simp

section \<open>Fourier Automorphism\<close>

lemma fourier_weyl_neg:
  assumes "T \<in> weyl_algebra"
  shows "-T \<in> weyl_algebra"
proof -
  have "0-T \<in> weyl_algebra" unfolding weyl_algebra_def
    by (rule op_adjoin.diff[OF op_adjoin_zero assms[unfolded weyl_algebra_def]])
  then show ?thesis by (simp only: diff_0)
qed
lemma fourier_alg_hom_diff:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)" "U \<in> weyl_algebra"
  shows "fourier_alg_hom (T-U) = fourier_alg_hom T - fourier_alg_hom U"
  using fourier_alg_hom_add[OF assms(1) fourier_weyl_neg[OF assms(2)]]
  by (simp only: diff_conv_add_uminus fourierAlgHom_map_neg[OF assms(2)])
lemma fourier_alg_hom_sum:
  assumes fin: "finite S"
    and cl: "\<And>u. u \<in> S \<Longrightarrow> f u \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "fourier_alg_hom (\<Sum>u\<in>S. f u) = (\<Sum>u\<in>S. fourier_alg_hom (f u))"
  using fin cl
proof (induction S rule: finite_induct)
  case empty show ?case by (simp only: sum.empty fourier_alg_hom_zero)
next
  case (insert x S)
  have fx: "f x \<in> weyl_algebra" by (rule insert.prems) simp
  have fs: "f u \<in> weyl_algebra" if "u\<in>S" for u by (rule insert.prems) (use that in simp)
  have sc: "(\<Sum>u\<in>S. f u) \<in> weyl_algebra" by (rule fourier_weyl_sum[OF fs])
  have ih: "fourier_alg_hom (\<Sum>u\<in>S. f u) = (\<Sum>u\<in>S. fourier_alg_hom (f u))"
    by (rule insert.IH[OF fs])
  show ?case by (simp only: sum.insert[OF insert.hyps] fourier_alg_hom_add[OF fx sc] ih)
qed
lemma fourier_exists_poly_mapping:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "\<exists>c :: (nat\<times>nat,'k) poly_mapping.
    finite_normal_sum (Poly_Mapping.keys c) (Poly_Mapping.lookup c) = T"
proof -
  let ?c = "biv_sparse (pbw_symbol T)"
  have eq: "finite_normal_sum (Poly_Mapping.keys ?c) (Poly_Mapping.lookup ?c) = T"
  proof (rule weyl_pbw_injective)
    show "finite_normal_sum (Poly_Mapping.keys ?c) (Poly_Mapping.lookup ?c) \<in> weyl_algebra"
      by (rule finite_normal_sum_in_weyl) simp
    show "T \<in> weyl_algebra" by (rule assms)
    fix i j
    show "pbw_coeff (finite_normal_sum (Poly_Mapping.keys ?c) (Poly_Mapping.lookup ?c)) i j =
      pbw_coeff T i j"
      by (simp add: pbw_coeff_finite_normal_sum Poly_Mapping.in_keys_iff
        lookup_biv_sparse weyl_symbol_coeff[OF assms])
  qed
  show ?thesis by (rule exI[of _ ?c]) (rule eq)
qed
lemma fourier_eq_algHom:
  assumes hT: "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "fourier_op T = fourier_alg_hom T"
proof -
  obtain c :: "(nat\<times>nat,'k) poly_mapping" where rep:
    "finite_normal_sum (Poly_Mapping.keys c) (Poly_Mapping.lookup c) = T"
    using fourier_exists_poly_mapping[OF hT] by blast
  let ?f = "\<lambda>u. (\<lambda>p. smult (Poly_Mapping.lookup c u) (normal_monomial (fst u) (snd u) p))"
  have cl: "?f u \<in> weyl_algebra" for u
    by (rule fourier_weyl_scale[OF normal_monomial_in_weyl])
  have fs: "finite_normal_sum (Poly_Mapping.keys c) (Poly_Mapping.lookup c) =
    (\<Sum>u\<in>Poly_Mapping.keys c. ?f u)"
    by (rule ext) (simp only: finite_normal_sum_def operator_sum_apply)
  have sumrep: "T = (\<Sum>u\<in>Poly_Mapping.keys c. ?f u)" using rep fs by simp
  have image: "fourier_alg_hom (?f u) = (\<lambda>p.
    smult (Poly_Mapping.lookup c u) (smult ((-1)^snd u) (op_comp (y_op ^^ fst u) (x_op ^^ snd u) p)))" for u
  proof -
    have mon: "fourier_alg_hom (normal_monomial (fst u) (snd u)) =
      (\<lambda>p. smult ((-1)^snd u) (op_comp (y_op ^^ fst u) (x_op ^^ snd u) p))"
      by (simp only: normal_monomial_def fourierAlgHom_normalMonomial)
    show ?thesis by (simp only: fourier_alg_hom_scale[OF normal_monomial_in_weyl] mon)
  qed
  have F: "fourier_alg_hom T = (\<Sum>u\<in>Poly_Mapping.keys c. (\<lambda>p.
    smult (Poly_Mapping.lookup c u) (smult ((-1)^snd u) (op_comp (y_op ^^ fst u) (x_op ^^ snd u) p))))"
    by (simp only: sumrep fourier_alg_hom_sum[OF Poly_Mapping.finite_keys cl] image)
  show ?thesis using fourier_eq_finitePBWSum[OF hT rep] F by simp
qed
lemma fourier_mul_A1:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes "P \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)" "Q \<in> weyl_algebra"
  shows "fourier_op (op_comp P Q) = op_comp (fourier_op P) (fourier_op Q)"
  by (simp only: fourier_eq_algHom[OF fourier_weyl_comp[OF assms]]
    fourier_eq_algHom[OF assms(1)] fourier_eq_algHom[OF assms(2)] fourier_alg_hom_comp[OF assms])
lemma fourierAlgHom_fourth:
  assumes "T \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "fourier_alg_hom (fourier_alg_hom (fourier_alg_hom (fourier_alg_hom T))) = T"
proof -
  have gx:
    "fourier_alg_hom (fourier_alg_hom (fourier_alg_hom (fourier_alg_hom (x_op :: 'k poly_operator)))) = x_op"
    by (simp only: fourierAlgHom_concreteX fourierAlgHom_concreteY
      fourierAlgHom_map_neg[OF weyl_x] fourierAlgHom_map_neg[OF weyl_y] minus_minus)
  have gy:
    "fourier_alg_hom (fourier_alg_hom (fourier_alg_hom (fourier_alg_hom (y_op :: 'k poly_operator)))) = y_op"
    by (simp only: fourierAlgHom_concreteX fourierAlgHom_concreteY
      fourierAlgHom_map_neg[OF weyl_x] fourierAlgHom_map_neg[OF weyl_y] minus_minus)
  show ?thesis using assms[unfolded weyl_algebra_def]
  proof (induction rule: op_adjoin.induct)
    case (generator U)
    then show ?case using gx gy by auto
  next
    case (scalar c)
    show ?case by (simp only: fourier_alg_hom_scalar)
  next
    case (add P Q)
    have p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra"
      using add.hyps by (simp_all only: weyl_algebra_def)
    show ?case by (simp only: fourier_alg_hom_add fourier_alg_hom_closed p q add.IH)
  next
    case (diff P Q)
    have p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra"
      using diff.hyps by (simp_all only: weyl_algebra_def)
    show ?case by (simp only: fourier_alg_hom_diff fourier_alg_hom_closed p q diff.IH)
  next
    case (comp P Q)
    have p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra"
      using comp.hyps by (simp_all only: weyl_algebra_def)
    show ?case by (simp only: fourier_alg_hom_comp fourier_alg_hom_closed p q comp.IH)
  qed
qed

definition fourier_alg_equiv :: "'k::field_char_0 poly_operator \<Rightarrow> 'k poly_operator" where
  "fourier_alg_equiv = fourier_alg_hom"
definition fourier_alg_inverse :: "'k::field_char_0 poly_operator \<Rightarrow> 'k poly_operator" where
  "fourier_alg_inverse T = fourier_alg_hom (fourier_alg_hom (fourier_alg_hom T))"
lemma fourier_alg_inverse_closed:
  "T\<in>weyl_algebra \<Longrightarrow> fourier_alg_inverse T\<in>weyl_algebra"
  unfolding fourier_alg_inverse_def by (intro fourier_alg_hom_closed)
lemma fourier_alg_inverse_left:
  "T\<in>weyl_algebra \<Longrightarrow> fourier_alg_inverse (fourier_alg_equiv T) = T"
  by (simp only: fourier_alg_inverse_def fourier_alg_equiv_def fourierAlgHom_fourth)
lemma fourier_alg_inverse_right:
  "T\<in>weyl_algebra \<Longrightarrow> fourier_alg_equiv (fourier_alg_inverse T) = T"
  by (simp only: fourier_alg_inverse_def fourier_alg_equiv_def fourierAlgHom_fourth)
lemma fourier_alg_equiv_bijective:
  "bij_betw (fourier_alg_equiv :: 'k::field_char_0 poly_operator \<Rightarrow> 'k poly_operator) weyl_algebra weyl_algebra"
proof (rule bij_betwI)
  show "fourier_alg_equiv \<in> weyl_algebra \<rightarrow> weyl_algebra"
    by (auto simp only: Pi_def fourier_alg_equiv_def intro: fourier_alg_hom_closed)
  show "fourier_alg_inverse \<in> weyl_algebra \<rightarrow> weyl_algebra"
    by (auto simp only: Pi_def intro: fourier_alg_inverse_closed)
  show "\<And>T. T\<in>weyl_algebra \<Longrightarrow> fourier_alg_inverse (fourier_alg_equiv T)=T"
    by (rule fourier_alg_inverse_left)
  show "\<And>T. T\<in>weyl_algebra \<Longrightarrow> fourier_alg_equiv (fourier_alg_inverse T)=T"
    by (rule fourier_alg_inverse_right)
qed
lemma fourier_alg_equiv_ring_iso:
  "fourier_alg_equiv \<in> ring_iso (weyl_operator_ring :: 'k::field_char_0 poly_operator ring) weyl_operator_ring"
  by (simp only: ring_iso_def mem_Collect_eq weyl_operator_ring_simps
    fourier_alg_equiv_def fourier_alg_hom_ring_hom fourier_alg_equiv_bijective[unfolded fourier_alg_equiv_def] simp_thms)
lemma fourier_alg_equiv_scalar:
  "fourier_alg_equiv (op_scalar c) = op_scalar c"
  by (simp only: fourier_alg_equiv_def fourier_alg_hom_scalar)
lemma fourier_add_A1:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes "P \<in> (weyl_algebra :: 'k::field_char_0 poly_operator set)" "Q \<in> weyl_algebra"
  shows "fourier_op (P+Q) = fourier_op P + fourier_op Q"
proof -
  have cl: "P+Q\<in>weyl_algebra" using assms
    unfolding weyl_algebra_def by (rule op_adjoin.add)
  show ?thesis by (simp only: fourier_eq_algHom[OF cl] fourier_eq_algHom[OF assms(1)]
    fourier_eq_algHom[OF assms(2)] fourier_alg_hom_add[OF assms])
qed

section \<open>Fourier Grade Mass\<close>

definition symbol_linear_map :: "'k::field_char_0 poly_operator \<Rightarrow> 'k bivariate" where
  "symbol_linear_map = pbw_symbol"
definition weyl_symbol_linear_contract :: "('k::field_char_0 poly_operator \<Rightarrow> 'k bivariate) \<Rightarrow> bool" where
  "weyl_symbol_linear_contract L \<longleftrightarrow>
    (\<forall>T\<in>weyl_algebra. \<forall>U\<in>weyl_algebra. T+U\<in>weyl_algebra \<and> L(T+U)=L T+L U) \<and>
    (\<forall>T\<in>weyl_algebra. \<forall>c. (\<lambda>p. smult c (T p))\<in>weyl_algebra \<and>
      L(\<lambda>p. smult c (T p))=smult [:c:] (L T))"
lemma symbol_linear_map_contract:
  "weyl_symbol_linear_contract (symbol_linear_map :: 'k::field_char_0 poly_operator \<Rightarrow> 'k bivariate)"
  unfolding weyl_symbol_linear_contract_def symbol_linear_map_def
  using weyl_symbol_add weyl_symbol_smult fourier_weyl_scale op_adjoin.add
  by (auto simp only: weyl_algebra_def)
lemma fourier_symbol_sum:
  assumes fin: "finite S"
    and cl: "\<And>u. u\<in>S \<Longrightarrow> f u\<in>(weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "pbw_symbol (\<Sum>u\<in>S. f u) = (\<Sum>u\<in>S. pbw_symbol (f u))"
  using fin cl
proof (induction S rule: finite_induct)
  case empty show ?case by (simp only: sum.empty pbw_symbol_zero)
next
  case (insert x S)
  have fx: "f x\<in>weyl_algebra" by (rule insert.prems) simp
  have fs: "f u\<in>weyl_algebra" if "u\<in>S" for u by (rule insert.prems) (use that in simp)
  have sc: "(\<Sum>u\<in>S. f u)\<in>weyl_algebra" by (rule fourier_weyl_sum[OF fs])
  show ?case by (simp only: sum.insert[OF insert.hyps] weyl_symbol_add[OF fx sc] insert.IH[OF fs])
qed
lemma symbol_fourierAlgHom_eq_sum:
  fixes T :: "'k::field_char_0 poly_operator" and c :: "(nat\<times>nat,'k) poly_mapping"
  assumes hT: "T\<in>weyl_algebra"
    and hc: "finite_normal_sum (Poly_Mapping.keys c) (Poly_Mapping.lookup c)=T"
  shows "pbw_symbol (fourier_alg_hom T) = (\<Sum>u\<in>Poly_Mapping.keys c.
    smult [:Poly_Mapping.lookup c u:] (smult [:(-1)^snd u:]
      (pbw_symbol (op_comp (y_op ^^ fst u) (x_op ^^ snd u)))))"
proof -
  let ?A = "\<lambda>u. op_comp (y_op ^^ fst u) (x_op ^^ snd u) :: 'k poly_operator"
  let ?f = "\<lambda>u. (\<lambda>p. smult (Poly_Mapping.lookup c u) (smult ((-1)^snd u) (?A u p)))"
  have ac: "?A u\<in>weyl_algebra" for u by (rule fourier_antinormal_in_weyl)
  have sc: "(\<lambda>p. smult ((-1)^snd u) (?A u p))\<in>weyl_algebra" for u
    by (rule fourier_weyl_scale[OF ac])
  have fc: "?f u\<in>weyl_algebra" for u by (rule fourier_weyl_scale[OF sc])
  have eq: "fourier_alg_hom T = (\<Sum>u\<in>Poly_Mapping.keys c. ?f u)"
    using fourier_eq_finitePBWSum[OF hT hc] fourier_eq_algHom[OF hT] by simp
  show ?thesis by (simp only: eq fourier_symbol_sum[OF Poly_Mapping.finite_keys fc]
    weyl_symbol_smult[OF sc] weyl_symbol_smult[OF ac])
qed
lemma fourier_gradeSupport_subset:
  assumes hT: "T\<in>(weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "pair_grade ` biv_support (pbw_symbol (fourier_alg_hom T)) \<subseteq>
    uminus ` (pair_grade ` biv_support (pbw_symbol T))"
proof -
  obtain c :: "(nat\<times>nat,'k) poly_mapping" where hc:
    "finite_normal_sum (Poly_Mapping.keys c) (Poly_Mapping.lookup c)=T"
    using fourier_exists_poly_mapping[OF hT] by blast
  have coeff: "pbw_coeff T (fst u) (snd u) = Poly_Mapping.lookup c u" for u
    by (simp add: hc[symmetric] pbw_coeff_finite_normal_sum Poly_Mapping.in_keys_iff)
  have support: "biv_support (pbw_symbol T) = Poly_Mapping.keys c"
    by (auto simp: biv_support_def weyl_symbol_coeff[OF hT] coeff Poly_Mapping.in_keys_iff)
  show ?thesis
  proof
    fix g assume "g\<in>pair_grade ` biv_support (pbw_symbol (fourier_alg_hom T))"
    then obtain e where eg: "g=pair_grade e" and es:
      "e\<in>biv_support (pbw_symbol (fourier_alg_hom T))" by blast
    have nz: "(\<Sum>u\<in>Poly_Mapping.keys c. biv_coeff
      (smult [:Poly_Mapping.lookup c u:] (smult [:(-1)^snd u:]
       (pbw_symbol (op_comp (y_op ^^ fst u) (x_op ^^ snd u))))) (fst e) (snd e)) \<noteq> 0"
      using es by (simp add: biv_support_def symbol_fourierAlgHom_eq_sum[OF hT hc] biv_coeff_sum)
    obtain u where uk: "u\<in>Poly_Mapping.keys c" and un:
      "biv_coeff (smult [:Poly_Mapping.lookup c u:] (smult [:(-1)^snd u:]
       (pbw_symbol (op_comp (y_op ^^ fst u) (x_op ^^ snd u))))) (fst e) (snd e) \<noteq> 0"
      using sum.not_neutral_contains_not_neutral[OF nz] by blast
    have esanti:
      "e\<in>biv_support (pbw_symbol (op_comp (y_op ^^ fst u) (x_op ^^ snd u) :: 'k poly_operator))"
      using un by (auto simp: biv_support_def)
    have grade: "pair_grade e = -pair_grade u"
      using grade_symbol_concreteAntiNormalMonomial[OF esanti]
      by (simp add: pair_grade_def)
    have us: "u\<in>biv_support (pbw_symbol T)" using uk by (simp only: support)
    show "g\<in>uminus ` (pair_grade ` biv_support (pbw_symbol T))"
      using us eg grade by blast
  qed
qed
lemma mass_fourierAlgHom_le:
  assumes "T\<in>(weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "weyl_mass (fourier_alg_hom T) \<le> weyl_mass T"
proof -
  have fin: "finite (pair_grade ` biv_support (pbw_symbol T))" by simp
  have a: "card (pair_grade ` biv_support (pbw_symbol (fourier_alg_hom T))) \<le>
    card (uminus ` (pair_grade ` biv_support (pbw_symbol T)))"
    by (rule card_mono[OF finite_imageI[OF fin] fourier_gradeSupport_subset[OF assms]])
  have b: "card (uminus ` (pair_grade ` biv_support (pbw_symbol T))) \<le>
    card (pair_grade ` biv_support (pbw_symbol T))" by (rule card_image_le[OF fin])
  show ?thesis unfolding weyl_mass_def by (rule order_trans[OF a b])
qed
lemma mass_fourierAlgHom:
  assumes "T\<in>(weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "weyl_mass (fourier_alg_hom T) = weyl_mass T"
proof -
  note a = mass_fourierAlgHom_le[OF assms]
  note b = mass_fourierAlgHom_le[OF fourier_alg_hom_closed[OF assms]]
  note c = mass_fourierAlgHom_le[OF fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF assms]]]
  note d = mass_fourierAlgHom_le[OF fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF assms]]]]
  have d': "weyl_mass T \<le> weyl_mass (fourier_alg_hom (fourier_alg_hom (fourier_alg_hom T)))"
    using d by (simp only: fourierAlgHom_fourth[OF assms])
  show ?thesis using a b c d' by linarith
qed
lemma mass_fourier_A1:
  assumes "T\<in>(weyl_algebra :: 'k::field_char_0 poly_operator set)"
  shows "weyl_mass (fourier_op T) = weyl_mass T"
  by (simp only: fourier_eq_algHom[OF assms] mass_fourierAlgHom[OF assms])

section \<open>Fourier Generation\<close>

definition weyl_alg_equiv_contract :: "('k::field poly_operator \<Rightarrow> 'k poly_operator) \<Rightarrow> bool" where
 "weyl_alg_equiv_contract E \<longleftrightarrow>
  E\<in>ring_iso weyl_operator_ring weyl_operator_ring \<and> (\<forall>c. E(op_scalar c)=op_scalar c)"

locale fourier_equivalence_transport =
 fixes E :: "'k::field poly_operator \<Rightarrow> 'k poly_operator"
 assumes equivalence: "weyl_alg_equiv_contract E"
begin
lemma hom: "E\<in>ring_hom (weyl_operator_ring :: 'k poly_operator ring) weyl_operator_ring"
 using equivalence by (simp only: weyl_alg_equiv_contract_def ring_iso_def mem_Collect_eq; blast)
lemma bij: "bij_betw E (weyl_algebra :: 'k poly_operator set) weyl_algebra"
 using equivalence
   by (simp only: weyl_alg_equiv_contract_def ring_iso_def mem_Collect_eq weyl_operator_ring_simps;
       blast)
lemma map_scalar: "E(op_scalar c)=op_scalar c"
 using equivalence by (auto simp only: weyl_alg_equiv_contract_def)
lemma map_closed: "T\<in>weyl_algebra \<Longrightarrow> E T\<in>weyl_algebra"
 using ring_hom_closed[OF hom] by (simp only: weyl_operator_ring_simps)
lemma map_add:
 "T\<in>weyl_algebra \<Longrightarrow> U\<in>weyl_algebra \<Longrightarrow> E(T+U)=E T+E U"
 using ring_hom_add[OF hom] by (simp only: weyl_operator_ring_simps)
lemma map_comp:
 "T\<in>weyl_algebra \<Longrightarrow> U\<in>weyl_algebra \<Longrightarrow> E(op_comp T U)=op_comp (E T) (E U)"
 using ring_hom_mult[OF hom] by (simp only: weyl_operator_ring_simps)
lemma map_zero: "E 0=0" using map_scalar[of 0] by (simp only: free_op_scalar_zero)
lemma map_neg:
 assumes "T\<in>weyl_algebra"
 shows "E(-T)=-E T"
proof -
 have "E T+E(-T)=0" using map_add[OF assms fourier_weyl_neg[OF assms]]
   by (simp only: add.right_inverse map_zero)
 then show ?thesis by (metis add_eq_0_iff)
qed
lemma map_diff:
 assumes "T\<in>weyl_algebra" "U\<in>weyl_algebra"
 shows "E(T-U)=E T-E U"
 using map_add[OF assms(1) fourier_weyl_neg[OF assms(2)]]
 by (simp only: diff_conv_add_uminus map_neg[OF assms(2)])
lemma generated_image:
 fixes P Q :: "'k poly_operator"
 assumes p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra" and t: "T\<in>op_adjoin {P,Q}"
 shows "E T\<in>op_adjoin {E P,E Q}"
proof -
 have sub: "op_adjoin {P,Q}\<subseteq>weyl_algebra"
   by (rule weyl_nested_adjoin) (use p q in auto)
 show ?thesis using t
 proof (induction rule: op_adjoin.induct)
  case (generator U)
  then show ?case by (auto intro: op_adjoin.generator)
 next
  case (scalar c)
  show ?case by (simp only: map_scalar) (rule op_adjoin.scalar)
 next
  case (add U V)
  have u: "U\<in>weyl_algebra" and v: "V\<in>weyl_algebra" using sub add.hyps by blast+
  show ?case by (simp only: map_add[OF u v]) (rule op_adjoin.add[OF add.IH])
 next
  case (diff U V)
  have u: "U\<in>weyl_algebra" and v: "V\<in>weyl_algebra" using sub diff.hyps by blast+
  show ?case by (simp only: map_diff[OF u v]) (rule op_adjoin.diff[OF diff.IH])
 next
  case (comp U V)
  have u: "U\<in>weyl_algebra" and v: "V\<in>weyl_algebra" using sub comp.hyps by blast+
  show ?case by (simp only: map_comp[OF u v]) (rule op_adjoin.comp[OF comp.IH])
 qed
qed
end

lemma adjoin_pair_eq_top_of_algEquiv:
 fixes E :: "'k::field poly_operator \<Rightarrow> 'k poly_operator" and P Q :: "'k poly_operator"
 assumes eqv: "weyl_alg_equiv_contract E" and p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra"
   and gen: "op_adjoin {P,Q}=weyl_algebra"
 shows "op_adjoin {E P,E Q}=weyl_algebra"
proof -
 interpret H: fourier_equivalence_transport E by (rule fourier_equivalence_transport.intro[OF eqv])
 have sub: "op_adjoin {E P,E Q}\<subseteq>weyl_algebra"
   by (rule weyl_nested_adjoin) (use H.map_closed[OF p] H.map_closed[OF q] in auto)
 have reverse: "weyl_algebra\<subseteq>op_adjoin {E P,E Q}"
 proof
  fix U :: "'k poly_operator"
  assume u: "U\<in>weyl_algebra"
  have image: "E ` weyl_algebra=weyl_algebra" using H.bij by (simp only: bij_betw_def; blast)
  have uim: "U\<in>E ` (weyl_algebra :: 'k poly_operator set)"
    using u by (simp only: image)
  obtain T where t: "T\<in>weyl_algebra" and et: "E T=U"
    using uim by (elim imageE; blast)
  have tg: "T\<in>op_adjoin {P,Q}" using t by (simp only: gen)
  show "U\<in>op_adjoin {E P,E Q}" using H.generated_image[OF p q tg] et by simp
 qed
 show ?thesis by (rule antisym[OF sub reverse])
qed
lemma canonical_fourier_equiv_contract:
 "weyl_alg_equiv_contract (fourier_alg_hom :: 'k::field_char_0 poly_operator \<Rightarrow> 'k poly_operator)"
 using fourier_alg_equiv_ring_iso[where 'k='k, unfolded fourier_alg_equiv_def]
   fourier_alg_hom_scalar
 by (auto simp only: weyl_alg_equiv_contract_def)
lemma adjoin_fourier_eq_top_iff:
 fixes P Q :: "'k::field_char_0 poly_operator"
 assumes p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra"
 shows "op_adjoin {fourier_alg_hom P,fourier_alg_hom Q}=weyl_algebra \<longleftrightarrow>
   op_adjoin {P,Q}=weyl_algebra"
proof
 assume h: "op_adjoin {fourier_alg_hom P,fourier_alg_hom Q}=weyl_algebra"
 note h2 = adjoin_pair_eq_top_of_algEquiv[OF canonical_fourier_equiv_contract
   fourier_alg_hom_closed[OF p] fourier_alg_hom_closed[OF q] h]
 note h3 = adjoin_pair_eq_top_of_algEquiv[OF canonical_fourier_equiv_contract
   fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF p]]
   fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF q]] h2]
 note h4 = adjoin_pair_eq_top_of_algEquiv[OF canonical_fourier_equiv_contract
   fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF p]]]
   fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF fourier_alg_hom_closed[OF q]]] h3]
 show "op_adjoin {P,Q}=weyl_algebra" using h4
   by (simp only: fourierAlgHom_fourth[OF p] fourierAlgHom_fourth[OF q])
next
 assume h: "op_adjoin {P,Q}=weyl_algebra"
 show "op_adjoin {fourier_alg_hom P,fourier_alg_hom Q}=weyl_algebra"
   by (rule adjoin_pair_eq_top_of_algEquiv[OF canonical_fourier_equiv_contract p q h])
qed
lemma isCounterexamplePair_fourier:
 fixes P Q :: "complex poly_operator"
 assumes "is_counterexample_pair P Q"
 shows "is_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
proof -
 have p: "P\<in>weyl_algebra" and q: "Q\<in>weyl_algebra" and comm: "op_comp Q P-op_comp P Q=id"
   and non: "op_adjoin {P,Q}\<noteq>weyl_algebra" using assms
     by (auto simp only: is_counterexample_pair_def)
 have mapped: "op_comp (fourier_alg_hom Q) (fourier_alg_hom P) -
    op_comp (fourier_alg_hom P) (fourier_alg_hom Q)=id"
 proof -
  have "fourier_alg_hom (op_comp Q P-op_comp P Q)=fourier_alg_hom id" using comm by simp
  then show ?thesis
    by (simp only: fourier_alg_hom_diff[OF fourier_weyl_comp[OF q p] fourier_weyl_comp[OF p q]]
    fourier_alg_hom_comp[OF q p] fourier_alg_hom_comp[OF p q] fourier_alg_hom_id)
 qed
 have nongeneration: "op_adjoin {fourier_alg_hom P,fourier_alg_hom Q}\<noteq>weyl_algebra"
   using non adjoin_fourier_eq_top_iff[OF p q] by blast
 show ?thesis using fourier_alg_hom_closed[OF p] fourier_alg_hom_closed[OF q] mapped nongeneration
   by (simp only: is_counterexample_pair_def simp_thms)
qed
lemma positive_weight_sum_of_crossing_range:
 fixes rho sigma :: int
 assumes "-rho<sigma"
 shows "0<rho+sigma"
 using assms by linarith

section \<open>Fourier Support Precursor\<close>

lemma fourier_support_precursor:
 fixes P::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra" and e: "e\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
 shows "\<exists>i j k::nat. (i,j)\<in>biv_support(pbw_symbol P) \<and>
   k\<le>i \<and> k\<le>j \<and> e=(j-k,i-k)"
proof -
 obtain c::"(nat\<times>nat,'k) poly_mapping" where expansion:
   "finite_normal_sum (Poly_Mapping.keys c)(Poly_Mapping.lookup c)=P"
   using fourier_exists_poly_mapping[OF P] by blast
 have coefficients: "pbw_coeff P (fst u)(snd u)=Poly_Mapping.lookup c u" for u
   by (simp add: expansion[symmetric] pbw_coeff_finite_normal_sum Poly_Mapping.in_keys_iff)
 have support: "biv_support(pbw_symbol P)=Poly_Mapping.keys c"
   by (auto simp: biv_support_def weyl_symbol_coeff[OF P] coefficients Poly_Mapping.in_keys_iff)
 have nonzero_sum: "(\<Sum>u\<in>Poly_Mapping.keys c. biv_coeff
   (smult [:Poly_Mapping.lookup c u:] (smult [:(-1)^snd u:]
   (pbw_symbol (op_comp (y_op ^^ fst u)(x_op ^^ snd u))))) (fst e)(snd e))\<noteq>0"
   using e by (simp add: biv_support_def symbol_fourierAlgHom_eq_sum[OF P expansion] biv_coeff_sum)
 obtain u where u: "u\<in>Poly_Mapping.keys c" and summand:
   "biv_coeff (smult [:Poly_Mapping.lookup c u:] (smult [:(-1)^snd u:]
   (pbw_symbol (op_comp (y_op ^^ fst u)(x_op ^^ snd u))))) (fst e)(snd e)\<noteq>0"
   using sum.not_neutral_contains_not_neutral[OF nonzero_sum] by blast
 have anti: "e\<in>biv_support(pbw_symbol(op_comp (y_op ^^ fst u)(x_op ^^ snd u)::'k poly_operator))"
   using summand by (auto simp: biv_support_def)
 have anti_sum: "(\<Sum>k\<le>min(snd u)(fst u). biv_coeff
   (biv_monom (of_nat ((fst u choose k)*nat_desc_factorial (snd u) k)::'k)
   (snd u-k)(fst u-k)) (fst e)(snd e))\<noteq>0"
   using anti by (simp add: biv_support_def symbol_concreteAntiNormalMonomial biv_coeff_sum)
 obtain k where k: "k\<le>min(snd u)(fst u)" and monomial:
   "biv_coeff (biv_monom (of_nat ((fst u choose k)*nat_desc_factorial (snd u) k)::'k)
   (snd u-k)(fst u-k)) (fst e)(snd e)\<noteq>0"
   using sum.not_neutral_contains_not_neutral[OF anti_sum] by auto
 have coordinates: "fst e=snd u-k" "snd e=fst u-k" using monomial by (auto split: if_splits)
 have original: "(fst u,snd u)\<in>biv_support(pbw_symbol P)" using u by (simp add: support)
 show ?thesis by (intro exI[of _ "fst u"] exI[of _ "snd u"] exI[of _ k])
   (use original k coordinates in \<open>auto simp: prod_eq_iff\<close>)
qed

lemma totalDeg_fourier_le:
 fixes P::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra"
 shows "total_degree(fourier_alg_hom P)\<le>total_degree P"
 unfolding total_degree_def[of "fourier_alg_hom P"]
proof (rule Max.boundedI)
 show "finite(insert 0 ((\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol(fourier_alg_hom P))))" by simp
 show "insert 0 ((\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol(fourier_alg_hom P)))\<noteq>{}" by simp
 show "\<And>x. x\<in>insert 0 ((\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol(fourier_alg_hom P))) \<Longrightarrow>
   x\<le>total_degree P"
 proof -
   fix x assume member: "x\<in>insert 0 ((\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol(fourier_alg_hom P)))"
   show "x\<le>total_degree P"
   proof (cases "x=0")
     case True then show ?thesis by simp
   next
     case False
     obtain e where e: "e\<in>biv_support(pbw_symbol(fourier_alg_hom P))" and x: "x=fst e+snd e"
       using member False by blast
     obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)"
       and ki: "k\<le>i" and kj: "k\<le>j" and coordinate: "e=(j-k,i-k)"
       using fourier_support_precursor[OF P e] by blast
     have image_member: "(\<lambda>u. fst u+snd u)(i,j)\<in>(\<lambda>u. fst u+snd u) ` biv_support(pbw_symbol P)"
       by (rule imageI[OF original])
     have bound: "i+j\<le>total_degree P"
       unfolding total_degree_def by (rule Max_ge) (use image_member in simp_all)
     show ?thesis using bound ki kj by (simp add: x coordinate; arith)
   qed
 qed
qed

lemma totalDeg_fourier_eq:
 fixes P::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra"
 shows "total_degree(fourier_alg_hom P)=total_degree P"
proof -
 have P1: "fourier_alg_hom P\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P])
 have P2: "fourier_alg_hom(fourier_alg_hom P)\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P1])
 have P3: "fourier_alg_hom(fourier_alg_hom(fourier_alg_hom P))\<in>weyl_algebra"
   by (rule fourier_alg_hom_closed[OF P2])
 have a: "total_degree(fourier_alg_hom P)\<le>total_degree P" by (rule totalDeg_fourier_le[OF P])
 have b: "total_degree(fourier_alg_hom(fourier_alg_hom P))\<le>total_degree(fourier_alg_hom P)"
   by (rule totalDeg_fourier_le[OF P1])
 have c: "total_degree(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom P)))\<le>
   total_degree(fourier_alg_hom(fourier_alg_hom P))" by (rule totalDeg_fourier_le[OF P2])
 have d: "total_degree P\<le>total_degree(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom P)))"
   using totalDeg_fourier_le[OF P3] by (simp only: fourierAlgHom_fourth[OF P])
 show ?thesis using a b c d by arith
qed

section \<open>Fourier Diagonal Symbol Algebra\<close>

text \<open>Actual commutative substitution X to Y, Y to -X. Outer polynomial
variable is Y, inner variable X. No support-only replacement is used.\<close>

definition diagonalFourierSymbol :: "complex bivariate \<Rightarrow> complex bivariate" where
 "diagonalFourierSymbol = biv_eval (\<lambda>c. [:[:c:]:])
    (biv_monom 1 0 1) (-biv_monom 1 1 0)"
lemma diagonalFourierSymbol_hom:
 "coefficient_hom diagonalFourierSymbol"
 unfolding diagonalFourierSymbol_def
 by (rule biv_eval_hom) (simp add: coefficient_hom_def one_pCons)
lemma diagonalFourierSymbol_add:
 "diagonalFourierSymbol(p+q)=diagonalFourierSymbol p+diagonalFourierSymbol q"
 using diagonalFourierSymbol_hom by (simp add: coefficient_hom_def)
lemma diagonalFourierSymbol_mult:
 "diagonalFourierSymbol(p*q)=diagonalFourierSymbol p*diagonalFourierSymbol q"
 using diagonalFourierSymbol_hom by (simp add: coefficient_hom_def)
lemma diagonalFourierSymbol_monomial:
 "diagonalFourierSymbol(biv_monom a i j)=smult [:(-1)^j:] (biv_monom a j i)"
proof -
 have sign_power: "((-1)::complex bivariate)^n=[:[:(-1)^n:]:]" for n
  by (induction n) (simp_all add: one_pCons)
 have h: "coefficient_hom (\<lambda>c::complex. [:[:c:]:])"
  by (simp add: coefficient_hom_def one_pCons)
 show ?thesis
  by (simp only: diagonalFourierSymbol_def biv_eval_monom[OF h])
    (simp add: biv_monom_def monom_power mult_monom power_minus'
      sign_power smult_monom mult_ac)
qed
lemma diagonalFourierSymbol_smult:
 "diagonalFourierSymbol(smult [:c:] p)=smult [:c:] (diagonalFourierSymbol p)"
proof -
 have scalar_image: "diagonalFourierSymbol [:[:c:]:]=[:[:c:]:]"
  using diagonalFourierSymbol_monomial[of c 0 0]
  by (simp add: biv_monom_def monom_0 one_pCons)
 show ?thesis using diagonalFourierSymbol_mult[of "[:[:c:]:]" p] scalar_image
  by (simp add: mult_pCons_left)
qed
lemma diagonalFourierSymbol_sum:
 "diagonalFourierSymbol(\<Sum>u\<in>S. f u)=(\<Sum>u\<in>S. diagonalFourierSymbol(f u))"
 by (rule coefficient_hom_sum[OF diagonalFourierSymbol_hom])
lemma diagonalFourierSymbol_coeff:
 "biv_coeff (diagonalFourierSymbol p) i j=(-1)^i*biv_coeff p j i"
proof -
 have expand: "diagonalFourierSymbol p=(\<Sum>u\<in>biv_support p.
  smult [:(-1)^snd u:] (biv_monom (biv_coeff p (fst u)(snd u))(snd u)(fst u)))"
  by (subst biv_reconstruct[symmetric, of p])
    (simp only: diagonalFourierSymbol_sum diagonalFourierSymbol_monomial)
 have eq: "(i=snd u \<and> j=fst u)\<longleftrightarrow>u=(j,i)" for u by (cases u) auto
 have delta: "biv_coeff
  (smult [:(-1)^snd u:] (biv_monom (biv_coeff p (fst u)(snd u))(snd u)(fst u))) i j=
  (if u=(j,i) then (-1)^i*biv_coeff p j i else 0)" for u
  by (cases u) (auto simp: eq)
 show ?thesis unfolding expand
  by (simp only: biv_coeff_sum delta sum.delta[OF finite_biv_support])
    (simp add: biv_support_def)
qed
lemma diagonalFourierSymbol_evaluation:
 "map_poly (\<lambda>q. poly q 1) (diagonalFourierSymbol p)=poly p ([:-1:]::complex poly)"
proof -
 let ?E="map_poly (\<lambda>q::complex poly. poly q 1)"
 let ?h="\<lambda>c::complex. [:c:]"
 have h: "coefficient_hom ?h" by (rule constant_polynomial_hom)
 have E: "coefficient_hom ?E"
  by (intro coefficient_hom_map_poly coefficient_hom_poly_eval)
 have F: "coefficient_hom (?E \<circ> diagonalFourierSymbol)"
  by (intro coefficient_hom_comp E diagonalFourierSymbol_hom)
 have scalar_eval: "?E(diagonalFourierSymbol(biv_monom c 0 0))=[:c:]" for c
  by (subst diagonalFourierSymbol_monomial)
    (simp add: biv_monom_def monom_0 one_pCons map_poly_pCons)
 have x_eval: "?E(diagonalFourierSymbol(biv_monom 1 1 0))=[:0,1:]"
  by (subst diagonalFourierSymbol_monomial)
    (simp add: biv_monom_def monom_0 one_pCons monom_Suc map_poly_pCons)
 have y_eval: "?E(diagonalFourierSymbol(biv_monom 1 0 1))=[:-1:]"
  by (subst diagonalFourierSymbol_monomial)
    (simp add: biv_monom_def monom_0 one_pCons monom_Suc map_poly_pCons)
 have map: "?E \<circ> diagonalFourierSymbol=biv_eval ?h [:0,1:] [:-1:]"
  by (rule biv_hom_uniqueness[OF h F])
    (simp_all only: comp_apply scalar_eval x_eval y_eval)
 have original: "(\<lambda>q::complex bivariate. poly q [:-1:])=biv_eval ?h [:0,1:] [:-1:]"
  by (rule biv_hom_uniqueness[OF h coefficient_hom_poly_eval])
    (simp_all add: biv_monom_def poly_monom monom_altdef)
 show ?thesis using fun_cong[OF map, of p] fun_cong[OF original, of p]
  by (simp add: comp_def)
qed

section \<open>Fourier Diagonal Symbol\<close>

lemma native_diagonal_component_sum:
 "weighted_component 1 1 N (\<Sum>u\<in>S. f u)=(\<Sum>u\<in>S. weighted_component 1 1 N (f u))"
 by (induction S rule: infinite_finite_induct) (simp_all add: weighted_component_add)
lemma native_support_total_bound:
 assumes "u\<in>biv_support(pbw_symbol P)"
 shows "fst u+snd u\<le>total_degree P"
 unfolding total_degree_def by (rule Max_ge) (use assms in auto)
lemma native_v_degree_diagonal_total:
 "v_degree 1 1 P=int(total_degree P)"
proof (cases "biv_support(pbw_symbol P)={}")
 case True then show ?thesis by (simp add: v_degree_def weighted_degree_def total_degree_def)
next
 case False
 let ?S="biv_support(pbw_symbol P)"
 let ?A="(\<lambda>u. fst u+snd u) ` ?S"
 have finite: "finite ?A" by simp
 have ne: "?A\<noteq>{}" using False by simp
 have total: "total_degree P=Max ?A"
  using finite ne by (simp add: total_degree_def Max_insert)
 obtain u where u: "u\<in>?S" and attained: "fst u+snd u=total_degree P"
  using Max_in[OF finite ne] by (auto simp only: total image_iff)
 have max_value: "Max(pair_weight 1 1 ` ?S)=int(total_degree P)"
 proof (rule Max_eqI)
  show "finite(pair_weight 1 1 ` ?S)" by simp
  show "\<And>w. w\<in>pair_weight 1 1 ` ?S \<Longrightarrow>w\<le>int(total_degree P)"
  proof -
   fix w assume "w\<in>pair_weight 1 1 ` ?S"
   then obtain v where member: "v\<in>?S" and w: "w=pair_weight 1 1 v" by blast
   have bound: "fst v+snd v\<le>total_degree P"
    by (rule native_support_total_bound[OF member])
   have cast: "int(fst v+snd v)\<le>int(total_degree P)" using bound by simp
   show "w\<le>int(total_degree P)" using cast
    by (simp add: w pair_weight_def of_nat_add)
  qed
  show "int(total_degree P)\<in>pair_weight 1 1 ` ?S"
   by (rule image_eqI[OF _ u]) (simp add: pair_weight_def attained[symmetric])
 qed
 show ?thesis using False max_value by (simp add: v_degree_def weighted_degree_def)
qed

lemma antinormal_diagonal_component:
 fixes i j N::nat
 assumes bound: "i+j\<le>N"
 shows "weighted_component 1 1 (int N)
  (pbw_symbol(op_comp (y_op ^^ i)(x_op ^^ j)::complex poly_operator))=
  (if i+j=N then biv_monom 1 j i else 0)"
proof -
 have component_identity: "weighted_component 1 1 (int N)
  (biv_monom (of_nat((i choose k)*nat_desc_factorial j k)::complex)(j-k)(i-k))=
  (if k=0 then (if i+j=N then biv_monom 1 j i else 0) else 0)"
  if k: "k\<le>min j i" for k
 proof (cases "k=0")
  case True then show ?thesis
   by (simp add: weighted_component_monom pair_weight_def add.commute)
 next
  case False
  have ki: "k\<le>i" and kj: "k\<le>j" using k by auto
  have "j-k+(i-k)<N" using bound ki kj False by arith
  then show ?thesis using False
   by (simp add: weighted_component_monom pair_weight_def)
 qed
 have sum_eq: "(\<Sum>k\<le>min j i. weighted_component 1 1 (int N)
  (biv_monom (of_nat((i choose k)*nat_desc_factorial j k)::complex)(j-k)(i-k)))=
  (\<Sum>k\<le>min j i. if k=0 then (if i+j=N then biv_monom 1 j i else 0) else 0)"
 proof (rule sum.cong[OF refl])
  fix k assume "k\<in>{..min j i}"
  then have "k\<le>min j i" by simp
  then show "weighted_component 1 1 (int N)
   (biv_monom (of_nat((i choose k)*nat_desc_factorial j k)::complex)(j-k)(i-k))=
   (if k=0 then (if i+j=N then biv_monom 1 j i else 0) else 0)"
   by (rule component_identity)
 qed
 show ?thesis
  by (simp only: symbol_concreteAntiNormalMonomial native_diagonal_component_sum sum_eq)
    simp
qed

lemma fourier_diagonal_component:
 fixes P::"complex poly_operator" and N::nat
 assumes P: "P\<in>weyl_algebra" and bound: "total_degree P\<le>N"
 shows "weighted_component 1 1 (int N)(pbw_symbol(fourier_alg_hom P))=
  diagonalFourierSymbol(weighted_component 1 1 (int N)(pbw_symbol P))"
proof -
 obtain c::"(nat\<times>nat,complex) poly_mapping" where expansion:
  "finite_normal_sum (Poly_Mapping.keys c)(Poly_Mapping.lookup c)=P"
  using fourier_exists_poly_mapping[OF P] by blast
 have coefficients: "pbw_coeff P (fst u)(snd u)=Poly_Mapping.lookup c u" for u
  by (simp add: expansion[symmetric] pbw_coeff_finite_normal_sum Poly_Mapping.in_keys_iff)
 have support: "biv_support(pbw_symbol P)=Poly_Mapping.keys c"
  by (auto simp: biv_support_def weyl_symbol_coeff[OF P] coefficients Poly_Mapping.in_keys_iff)
 have original: "pbw_symbol P=(\<Sum>u\<in>Poly_Mapping.keys c.
  biv_monom(Poly_Mapping.lookup c u)(fst u)(snd u))"
  using pbw_symbol_finite_normal_sum[of "Poly_Mapping.keys c" "Poly_Mapping.lookup c"]
  by (simp add: expansion)
 have component_identity: "weighted_component 1 1 (int N)
  (smult [:Poly_Mapping.lookup c u:] (smult [:(-1)^snd u:]
   (pbw_symbol(op_comp(y_op ^^ fst u)(x_op ^^ snd u)))))=
  diagonalFourierSymbol(weighted_component 1 1 (int N)
   (biv_monom(Poly_Mapping.lookup c u)(fst u)(snd u)))"
  if u: "u\<in>Poly_Mapping.keys c" for u
 proof -
  have raw: "u\<in>biv_support(pbw_symbol P)" using u by(simp only: support)
  have deg: "fst u+snd u\<le>N"
   using native_support_total_bound[OF raw] bound by arith
  have original_component: "weighted_component 1 1 (int N)
   (biv_monom(Poly_Mapping.lookup c u)(fst u)(snd u))=
   (if fst u+snd u=N then biv_monom(Poly_Mapping.lookup c u)(fst u)(snd u) else 0)"
   by (simp only: weighted_component_monom pair_weight_def fst_conv snd_conv)
     (simp add: of_nat_add)
  have zero_image: "diagonalFourierSymbol 0=0"
   using diagonalFourierSymbol_hom unfolding coefficient_hom_def by blast
  show ?thesis
   by (simp only: weighted_component_smult antinormal_diagonal_component[OF deg]
       original_component if_distrib diagonalFourierSymbol_monomial zero_image)
     (simp add: biv_monom_def smult_monom add.commute)
 qed
 show ?thesis
  by (simp only: symbol_fourierAlgHom_eq_sum[OF P expansion]
    native_diagonal_component_sum original diagonalFourierSymbol_sum;
    rule sum.cong; simp only: component_identity)
qed

lemma fourier_diagonal_leadingForm:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra"
 shows "leading_form 1 1(fourier_alg_hom P)=diagonalFourierSymbol(leading_form 1 1 P)"
 using fourier_diagonal_component[OF P order_refl]
 by (simp add: leading_form_def native_v_degree_diagonal_total totalDeg_fourier_eq[OF P])
lemma counterexample_fourier_diagonal_leadingForm:
 fixes P Q::"complex poly_operator"
 assumes "is_counterexample_pair P Q"
 shows "leading_form 1 1(fourier_alg_hom P)=diagonalFourierSymbol(leading_form 1 1 P)"
 by (rule fourier_diagonal_leadingForm) (use assms in \<open>simp add: is_counterexample_pair_def\<close>)
lemma cut_fourier_diagonal_evaluation:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra"
 shows "cut_poly 1 1(fourier_alg_hom P)=poly(leading_form 1 1 P)([:-1:]::complex poly)"
 by (simp only: cut_poly_def fourier_diagonal_leadingForm[OF P]
   diagonalFourierSymbol_evaluation)

end
