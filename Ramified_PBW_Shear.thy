theory Ramified_PBW_Shear
  imports Ramified_Laurent_Operators
begin

text \<open>Ramified PBW uniqueness and weight data, shifted operator algebras, shear
intertwining, and ramified shear automorphisms.\<close>

section \<open>Ramified PBW Unique\<close>

text \<open>R1B retains the source proof architecture: the linear evaluation
range contains the normal span; positive-index injectivity then gives uniqueness.
Coefficient sequences have finite natural-order support with arbitrary complex
Laurent coefficients. No truncation or positivity condition on coefficients is used.\<close>

definition ramified_pbw_smult ::
  "complex \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_pbw_smult c a = Poly_Mapping.map (laurent_smult c) a"

lemma ramified_pbw_smult_lookup [simp]:
  "Poly_Mapping.lookup (ramified_pbw_smult c a) j =
    laurent_smult c (Poly_Mapping.lookup a j)"
  by (simp add: ramified_pbw_smult_def Poly_Mapping.map.rep_eq when_def
      laurent_smult_as_multiplication)

lemma ramified_pbw_smult_keys:
  "Poly_Mapping.keys (ramified_pbw_smult c a) \<subseteq> Poly_Mapping.keys a"
  by (auto simp: Poly_Mapping.in_keys_iff laurent_smult_as_multiplication)

lemma ramified_normal_eval_expand:
  assumes "finite S" "Poly_Mapping.keys a \<subseteq> S"
  shows "ramified_normal_eval l a g =
    (\<Sum>j\<in>S. Poly_Mapping.lookup a j * (ramified_derivative l ^^ j) g)"
  unfolding ramified_normal_eval_apply
  by (rule sum.mono_neutral_cong_left)
     (use assms in \<open>auto simp: Poly_Mapping.in_keys_iff\<close>)

lemma ramified_normal_eval_smult:
  "ramified_normal_eval l (ramified_pbw_smult c a) =
    normal_smult c (ramified_normal_eval l a)"
proof (rule ext)
  fix g
  have expanded:
    "ramified_normal_eval l (ramified_pbw_smult c a) g =
      (\<Sum>j\<in>Poly_Mapping.keys a.
        laurent_smult c (Poly_Mapping.lookup a j) * (ramified_derivative l ^^ j) g)"
    using ramified_normal_eval_expand[
        where S="Poly_Mapping.keys a" and a="ramified_pbw_smult c a" and l=l and g=g]
      ramified_pbw_smult_keys[of c a] by simp
  have "ramified_normal_eval l (ramified_pbw_smult c a) g =
      (\<Sum>j\<in>Poly_Mapping.keys a.
        laurent_smult c (Poly_Mapping.lookup a j) * (ramified_derivative l ^^ j) g)"
    by (rule expanded)
  also have "\<dots> = laurent_smult c
      (\<Sum>j\<in>Poly_Mapping.keys a.
        Poly_Mapping.lookup a j * (ramified_derivative l ^^ j) g)"
    by (simp add: laurent_smult_as_multiplication sum_distrib_left mult.assoc)
  also have "\<dots> = normal_smult c (ramified_normal_eval l a) g"
    by (simp only: normal_smult_def ramified_normal_eval_apply)
  finally show "ramified_normal_eval l (ramified_pbw_smult c a) g =
    normal_smult c (ramified_normal_eval l a) g" .
qed

definition ramified_coeff_mul_linear :: "ramified_laurent \<Rightarrow> laurent_operator" where
  "ramified_coeff_mul_linear = ramified_coeff_mul"

lemma ramified_coeff_mul_linear_carrier:
  "laurent_linear (ramified_coeff_mul_linear f)"
  by (simp add: ramified_coeff_mul_linear_def ramified_coeff_mul_linear)

lemma ramified_coeff_mul_linear_add:
  "ramified_coeff_mul_linear (f + g) =
    ramified_coeff_mul_linear f + ramified_coeff_mul_linear g"
  by (rule ext)
     (simp add: ramified_coeff_mul_linear_def ramified_coeff_mul_def algebra_simps)

lemma ramified_coeff_mul_linear_smult:
  "ramified_coeff_mul_linear (laurent_smult c f) =
    normal_smult c (ramified_coeff_mul_linear f)"
  by (rule ext)
     (simp add: ramified_coeff_mul_linear_def ramified_coeff_mul_def normal_smult_def
        laurent_smult_as_multiplication mult.assoc)

definition ramified_normal_eval_linear ::
  "nat \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> laurent_operator" where
  "ramified_normal_eval_linear l = ramified_normal_eval l"

lemma ramified_normal_eval_linear_carrier:
  "laurent_linear (ramified_normal_eval_linear l a)"
  by (simp add: ramified_normal_eval_linear_def ramified_normal_eval_linear)

lemma ramified_normal_eval_linear_add:
  "ramified_normal_eval_linear l (a + b) =
    ramified_normal_eval_linear l a + ramified_normal_eval_linear l b"
  by (simp add: ramified_normal_eval_linear_def ramified_normal_eval_add)

lemma ramified_normal_eval_linear_smult:
  "ramified_normal_eval_linear l (ramified_pbw_smult c a) =
    normal_smult c (ramified_normal_eval_linear l a)"
  by (simp add: ramified_normal_eval_linear_def ramified_normal_eval_smult)

lemma ramified_normal_eval_linear_apply:
  "ramified_normal_eval_linear l a = ramified_normal_eval l a"
  by (simp add: ramified_normal_eval_linear_def)

lemma ramified_normal_eval_linear_single:
  "ramified_normal_eval_linear l (Poly_Mapping.single n f) =
    laurent_comp (ramified_coeff_mul f) (ramified_derivative l ^^ n)"
  by (simp add: ramified_normal_eval_linear_def ramified_normal_eval_single)

lemma ramified_normal_eval_range_submodule:
  "laurent_submodule (range (ramified_normal_eval l))"
proof (unfold laurent_submodule_def, intro conjI)
  show "\<forall>T\<in>range (ramified_normal_eval l). laurent_linear T"
    by (auto intro: ramified_normal_eval_linear)
  show "0 \<in> range (ramified_normal_eval l)"
    by (rule image_eqI[where x=0]) simp_all
  show "\<forall>T\<in>range (ramified_normal_eval l).
    \<forall>U\<in>range (ramified_normal_eval l). T + U \<in> range (ramified_normal_eval l)"
  proof (intro ballI)
    fix T U
    assume T: "T \<in> range (ramified_normal_eval l)"
      and U: "U \<in> range (ramified_normal_eval l)"
    obtain a b where T': "T = ramified_normal_eval l a"
      and U': "U = ramified_normal_eval l b" using T U by blast
    show "T + U \<in> range (ramified_normal_eval l)"
      unfolding T' U'
      by (rule image_eqI[where x="a + b"])
         (simp_all add: ramified_normal_eval_add)
  qed
  show "\<forall>c T. T \<in> range (ramified_normal_eval l) \<longrightarrow>
    normal_smult c T \<in> range (ramified_normal_eval l)"
  proof (intro allI impI)
    fix c T
    assume "T \<in> range (ramified_normal_eval l)"
    then obtain a where T: "T = ramified_normal_eval l a" by blast
    show "normal_smult c T \<in> range (ramified_normal_eval l)"
      unfolding T
      by (rule image_eqI[where x="ramified_pbw_smult c a"])
         (simp_all add: ramified_normal_eval_smult)
  qed
qed

lemma normal_span_in_evaluation_range:
  "normal_span l \<subseteq> range (ramified_normal_eval l)"
proof (rule normal_span_least)
  show "range (normal_atom l) \<subseteq> range (ramified_normal_eval l)"
  proof
    fix T assume "T \<in> range (normal_atom l)"
    then obtain f n where T: "T = normal_atom l (f,n)" by auto
    show "T \<in> range (ramified_normal_eval l)"
      unfolding T normal_atom_def
      by (rule image_eqI[where x="Poly_Mapping.single n f"])
         (simp_all add: ramified_normal_eval_single)
  qed
  show "laurent_submodule (range (ramified_normal_eval l))"
    by (rule ramified_normal_eval_range_submodule)
qed

theorem ramified_operator_algebra_exists_coefficients:
  assumes "T \<in> ramified_operator_algebra l"
  shows "\<exists>a :: ramified_pbw_coefficients. ramified_normal_eval l a = T"
  using normal_span_in_evaluation_range ramified_operator_algebra_normal[OF assms]
  by blast

theorem ramified_operator_algebra_unique_coefficients:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
  shows "\<exists>!a :: ramified_pbw_coefficients. ramified_normal_eval l a = T"
proof -
  obtain a where a: "ramified_normal_eval l a = T"
    using ramified_operator_algebra_exists_coefficients[OF assms(2)] by blast
  show ?thesis
  proof (rule ex1I[where a=a])
    show "ramified_normal_eval l a = T" by (rule a)
  next
    fix b assume b: "ramified_normal_eval l b = T"
    show "b = a"
    proof (rule injD[OF ramified_normal_eval_injective[OF assms(1)]])
      show "ramified_normal_eval l b = ramified_normal_eval l a" using b a by simp
    qed
  qed
qed

section \<open>Ramified PBW Data\<close>

text \<open>The source's proof argument and algebra subtype are explicit
premises in HOL. Choice below uses the already proved unique expansion.
No claim is made about canonical data outside that source domain.\<close>

definition ramified_pbw_coeffs ::
  "nat \<Rightarrow> laurent_operator \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_pbw_coeffs l T = (THE a. ramified_normal_eval l a = T)"

lemma ramified_pbw_coeffs_eval:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
  shows "ramified_normal_eval l (ramified_pbw_coeffs l T) = T"
  unfolding ramified_pbw_coeffs_def
  by (rule theI'[where P="\<lambda>a. ramified_normal_eval l a = T"])
     (rule ramified_operator_algebra_unique_coefficients[OF assms])

lemma ramified_pbw_coeffs_eq_of_eval:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
    "ramified_normal_eval l a = T"
  shows "ramified_pbw_coeffs l T = a"
proof (rule injD[OF ramified_normal_eval_injective[OF assms(1)]])
  show "ramified_normal_eval l (ramified_pbw_coeffs l T) = ramified_normal_eval l a"
    using ramified_pbw_coeffs_eval[OF assms(1,2)] assms(3) by simp
qed

definition ramified_pbw_order :: "nat \<Rightarrow> laurent_operator \<Rightarrow> nat" where
  "ramified_pbw_order l T = Max (insert 0 (Poly_Mapping.keys (ramified_pbw_coeffs l T)))"

lemma ramified_pbw_coeffs_eq_zero_of_order_lt:
  assumes "0 < l" "T \<in> ramified_operator_algebra l" "ramified_pbw_order l T < j"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l T) j = 0"
proof (rule ccontr)
  assume "Poly_Mapping.lookup (ramified_pbw_coeffs l T) j \<noteq> 0"
  then have key: "j \<in> Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    by (simp add: Poly_Mapping.in_keys_iff)
  have "j \<le> ramified_pbw_order l T"
    unfolding ramified_pbw_order_def by (intro Max_ge) (use key in auto)
  then show False using assms(3) by simp
qed

definition ramified_pbw_coeff ::
  "nat \<Rightarrow> laurent_operator \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> complex" where
  "ramified_pbw_coeff l T i j =
    Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j) i"

definition ramified_pbw_support ::
  "nat \<Rightarrow> laurent_operator \<Rightarrow> (int \<times> nat) set" where
  "ramified_pbw_support l T =
    (\<Union>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      image (\<lambda>i. (i,j)) (Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j)))"

lemma ramified_pbw_support_finite:
  "finite (ramified_pbw_support l T)"
  by (simp add: ramified_pbw_support_def)

lemma ramified_pbw_support_mem_iff:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
  shows "(i,j) \<in> ramified_pbw_support l T \<longleftrightarrow> ramified_pbw_coeff l T i j \<noteq> 0"
proof
  assume "(i,j) \<in> ramified_pbw_support l T"
  then show "ramified_pbw_coeff l T i j \<noteq> 0"
    by (auto simp: ramified_pbw_support_def ramified_pbw_coeff_def
        Poly_Mapping.in_keys_iff)
next
  assume nonzero: "ramified_pbw_coeff l T i j \<noteq> 0"
  have outer_nonzero: "Poly_Mapping.lookup (ramified_pbw_coeffs l T) j \<noteq> 0"
  proof
    assume "Poly_Mapping.lookup (ramified_pbw_coeffs l T) j = 0"
    then show False using nonzero by (simp add: ramified_pbw_coeff_def)
  qed
  have outer_key: "j \<in> Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    using outer_nonzero by (simp add: Poly_Mapping.in_keys_iff)
  have inner_key: "i \<in> Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j)"
    using nonzero by (simp add: ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)
  show "(i,j) \<in> ramified_pbw_support l T"
    unfolding ramified_pbw_support_def using outer_key inner_key by blast
qed

lemma ramified_pbw_support_order_bound:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
    "(i,j) \<in> ramified_pbw_support l T"
  shows "j \<le> ramified_pbw_order l T"
proof (rule ccontr)
  assume "\<not> j \<le> ramified_pbw_order l T"
  then have z: "Poly_Mapping.lookup (ramified_pbw_coeffs l T) j = 0"
    by (intro ramified_pbw_coeffs_eq_zero_of_order_lt[OF assms(1,2)]) simp
  have "ramified_pbw_coeff l T i j \<noteq> 0"
    using ramified_pbw_support_mem_iff[OF assms(1,2)] assms(3) by blast
  then show False by (simp add: ramified_pbw_coeff_def z)
qed

definition ramified_weight :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<times> nat \<Rightarrow> int" where
  "ramified_weight l rho sigma p = rho * fst p + int l * sigma * int (snd p)"

definition ramified_weight_deg ::
  "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> laurent_operator \<Rightarrow> int" where
  "ramified_weight_deg l rho sigma T =
    (if ramified_pbw_support l T = {} then 0
     else Max (image (ramified_weight l rho sigma) (ramified_pbw_support l T)))"

definition ramified_leading_support ::
  "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> laurent_operator \<Rightarrow> (int \<times> nat) set" where
  "ramified_leading_support l rho sigma T =
    {p \<in> ramified_pbw_support l T.
      ramified_weight l rho sigma p = ramified_weight_deg l rho sigma T}"

lemma ramified_leading_support_finite:
  "finite (ramified_leading_support l rho sigma T)"
  using ramified_pbw_support_finite[of l T]
  by (simp add: ramified_leading_support_def)

text \<open>Carrier and singleton adapters validate the representation choices
against evaluators already checked in the previous slice.\<close>

lemma ramified_pbw_coeffs_zero:
  assumes "0 < l"
  shows "ramified_pbw_coeffs l 0 = 0"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: assms ramified_operator_algebra_def)

lemma ramified_pbw_zero_data:
  assumes "0 < l"
  shows "ramified_pbw_order l 0 = 0"
    "ramified_pbw_support l 0 = {}"
    "ramified_weight_deg l rho sigma 0 = 0"
    "ramified_leading_support l rho sigma 0 = {}"
  by (simp_all add: ramified_pbw_order_def ramified_pbw_support_def
      ramified_weight_deg_def ramified_leading_support_def ramified_pbw_coeffs_zero[OF assms])

lemma ramified_pbw_coeffs_coeff_mul:
  assumes "0 < l"
  shows "ramified_pbw_coeffs l (ramified_coeff_mul f) = Poly_Mapping.single 0 f"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: assms coeff_mem_ramified_operator_algebra
       ramified_normal_eval_single laurent_comp_def)

lemma ramified_pbw_coeffs_derivative:
  assumes "0 < l"
  shows "ramified_pbw_coeffs l (ramified_derivative l) = Poly_Mapping.single 1 1"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: assms derivative_mem_ramified_operator_algebra
       ramified_normal_eval_single ramified_coeff_mul_one)

lemma ramified_pbw_support_coeff_mul:
  assumes "0 < l"
  shows "ramified_pbw_support l (ramified_coeff_mul f) =
    image (\<lambda>i. (i,0)) (Poly_Mapping.keys f)"
  by (cases "f = 0")
     (simp_all add: ramified_pbw_support_def ramified_pbw_coeffs_coeff_mul[OF assms])

section \<open>Ramified Shear Base\<close>

lemma ramified_algebra_add:
  "T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   T + U \<in> ramified_operator_algebra l"
  by (simp add: ramified_operator_algebra_def laurent_adjoin.add)

lemma ramified_algebra_diff:
  "T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   T - U \<in> ramified_operator_algebra l"
  by (simp add: ramified_operator_algebra_def laurent_adjoin.diff)

lemma ramified_algebra_comp:
  "T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   laurent_comp T U \<in> ramified_operator_algebra l"
  by (simp add: ramified_operator_algebra_def laurent_adjoin.comp)

lemma ramified_algebra_smult:
  "T \<in> ramified_operator_algebra l \<Longrightarrow> normal_smult c T \<in> ramified_operator_algebra l"
  by (simp add: ramified_operator_algebra_def normal_smult_def laurent_adjoin_smult)

definition ramified_shifted_Y :: "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator" where
  "ramified_shifted_Y l h = ramified_derivative l + ramified_coeff_mul h"

lemma ramified_shifted_Y_linear:
  "laurent_linear (ramified_shifted_Y l h)"
  by (simp add: ramified_shifted_Y_def laurent_linear_add
      ramified_derivative_linear ramified_coeff_mul_linear)

lemma ramified_shifted_Y_normal_order:
  "laurent_comp (ramified_shifted_Y l h) (ramified_coeff_mul f) =
   laurent_comp (ramified_coeff_mul f) (ramified_shifted_Y l h) +
     ramified_coeff_mul (ramified_derivative l f)"
  by (rule ext)
     (simp add: ramified_shifted_Y_def laurent_comp_def ramified_coeff_mul_def
       ramified_derivative_mul algebra_simps)

definition ramified_shifted_algebra ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator set" where
  "ramified_shifted_algebra l h =
   laurent_adjoin (range ramified_coeff_mul \<union> {ramified_shifted_Y l h})"

lemma ramified_shifted_algebra_eq:
  "ramified_shifted_algebra l h = ramified_operator_algebra l"
proof (rule equalityI)
  show "ramified_shifted_algebra l h \<subseteq> ramified_operator_algebra l"
    unfolding ramified_shifted_algebra_def
    by (rule laurent_adjoin_least[OF _ ramified_operator_algebra_subalgebra])
       (auto simp: ramified_shifted_Y_def intro: coeff_mem_ramified_operator_algebra
         derivative_mem_ramified_operator_algebra ramified_algebra_add)
  have sub: "laurent_subalgebra (ramified_shifted_algebra l h)"
    unfolding ramified_shifted_algebra_def
    by (rule laurent_adjoin_subalgebra)
       (auto intro: ramified_coeff_mul_linear ramified_shifted_Y_linear)
  have coeff: "ramified_coeff_mul f \<in> ramified_shifted_algebra l h" for f
    by (auto simp: ramified_shifted_algebra_def intro: laurent_adjoin.generator)
  have shift: "ramified_shifted_Y l h \<in> ramified_shifted_algebra l h"
    by (auto simp: ramified_shifted_algebra_def intro: laurent_adjoin.generator)
  have deriv: "ramified_derivative l \<in> ramified_shifted_algebra l h"
  proof -
    have "ramified_shifted_Y l h - ramified_coeff_mul h \<in> ramified_shifted_algebra l h"
      using sub coeff[of h] shift by (auto simp: laurent_subalgebra_def)
    then show ?thesis by (simp add: ramified_shifted_Y_def)
  qed
  show "ramified_operator_algebra l \<subseteq> ramified_shifted_algebra l h"
    by (rule ramified_operator_algebra_least[OF sub coeff deriv])
qed

lemma ramified_shifted_Y_X_comm:
  "0 < l \<Longrightarrow>
   laurent_comp (ramified_shifted_Y l h) (ramified_X l) -
   laurent_comp (ramified_X l) (ramified_shifted_Y l h) = id"
  by (rule ext)
     (simp add: ramified_shifted_Y_def laurent_comp_def ramified_X_def
       ramified_coeff_mul_def ramified_derivative_mul ramified_derivative_X
       algebra_simps)

section \<open>Ramified Shear Candidate\<close>

definition ramified_shift_eval ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> laurent_operator" where
  "ramified_shift_eval l h a = (\<Sum>j\<in>Poly_Mapping.keys a.
    laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j)) (ramified_shifted_Y l h ^^ j))"

lemma ramified_shifted_Y_mem:
  "ramified_shifted_Y l h \<in> ramified_operator_algebra l"
  by (simp add: ramified_shifted_Y_def ramified_algebra_add
      derivative_mem_ramified_operator_algebra coeff_mem_ramified_operator_algebra)

lemma ramified_algebra_sum:
  "finite S \<Longrightarrow> (\<And>j. j \<in> S \<Longrightarrow> F j \<in> ramified_operator_algebra l) \<Longrightarrow>
   (\<Sum>j\<in>S. F j) \<in> ramified_operator_algebra l"
  by (induction S rule: finite_induct)
     (auto simp: ramified_operator_algebra_def intro: laurent_adjoin.add)

lemma ramified_shift_eval_mem:
  "ramified_shift_eval l h a \<in> ramified_operator_algebra l"
  unfolding ramified_shift_eval_def
  by (intro ramified_algebra_sum Poly_Mapping.finite_keys ramified_algebra_comp
      coeff_mem_ramified_operator_algebra)
     (unfold ramified_operator_algebra_def,
      rule laurent_adjoin_iterate,
      rule ramified_shifted_Y_mem[unfolded ramified_operator_algebra_def])

lemma ramified_shift_eval_carrier:
  "laurent_linear (ramified_shift_eval l h a)"
  by (rule ramified_operator_algebra_linear[OF ramified_shift_eval_mem])

definition ramified_shear_candidate ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "ramified_shear_candidate l h T = ramified_shift_eval l h (ramified_pbw_coeffs l T)"

lemma ramified_shear_candidate_mem:
  "ramified_shear_candidate l h T \<in> ramified_operator_algebra l"
  by (simp add: ramified_shear_candidate_def ramified_shift_eval_mem)

lemma ramified_shift_eval_zero [simp]: "ramified_shift_eval l h 0 = 0"
  by (simp add: ramified_shift_eval_def)

lemma ramified_shift_eval_single:
  "ramified_shift_eval l h (Poly_Mapping.single j f) =
   laurent_comp (ramified_coeff_mul f) (ramified_shifted_Y l h ^^ j)"
  by (cases "f = 0")
     (simp_all add: ramified_shift_eval_def ramified_coeff_mul_def laurent_comp_def fun_eq_iff)

definition ramified_coeff_gen :: "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator" where
  "ramified_coeff_gen l f = ramified_coeff_mul f"

definition ramified_Y_gen :: "nat \<Rightarrow> laurent_operator" where
  "ramified_Y_gen l = ramified_derivative l"

lemma ramified_coeff_gen_carrier:
  "ramified_coeff_gen l f \<in> ramified_operator_algebra l"
  by (simp add: ramified_coeff_gen_def coeff_mem_ramified_operator_algebra)

lemma ramified_Y_gen_carrier:
  "ramified_Y_gen l \<in> ramified_operator_algebra l"
  by (simp add: ramified_Y_gen_def derivative_mem_ramified_operator_algebra)

lemma ramified_pbw_coeffs_coeff_gen:
  "0 < l \<Longrightarrow> ramified_pbw_coeffs l (ramified_coeff_gen l f) = Poly_Mapping.single 0 f"
  by (simp add: ramified_coeff_gen_def ramified_pbw_coeffs_coeff_mul)

lemma ramified_pbw_coeffs_Y_gen:
  "0 < l \<Longrightarrow> ramified_pbw_coeffs l (ramified_Y_gen l) = Poly_Mapping.single 1 1"
  by (simp add: ramified_Y_gen_def ramified_pbw_coeffs_derivative)

lemma ramified_shear_candidate_coeff_gen:
  "0 < l \<Longrightarrow> ramified_shear_candidate l h (ramified_coeff_gen l f) = ramified_coeff_gen l f"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_coeff_gen
      ramified_shift_eval_single ramified_coeff_gen_def ramified_pbw_coeffs_coeff_mul)

lemma ramified_shear_candidate_Y_gen:
  "0 < l \<Longrightarrow> ramified_shear_candidate l h (ramified_Y_gen l) = ramified_shifted_Y l h"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_Y_gen
      ramified_shift_eval_single ramified_coeff_mul_one)

lemma ramified_shifted_Y_zero:
  "ramified_shifted_Y l 0 = ramified_derivative l"
  by (simp add: ramified_shifted_Y_def ramified_coeff_mul_def fun_eq_iff)

lemma ramified_shear_candidate_zero:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l 0 T = T"
  by (simp add: ramified_shear_candidate_def ramified_shift_eval_def
      ramified_shifted_Y_zero ramified_normal_eval_def[symmetric] ramified_pbw_coeffs_eval)

definition ramified_shift_eval_linear ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> laurent_operator" where
  "ramified_shift_eval_linear l h = ramified_shift_eval l h"

lemma ramified_shift_eval_linear_apply:
  "ramified_shift_eval_linear l h a = ramified_shift_eval l h a"
  by (simp add: ramified_shift_eval_linear_def)

lemma ramified_shift_eval_add:
  "ramified_shift_eval l h (a+b) = ramified_shift_eval l h a + ramified_shift_eval l h b"
  unfolding ramified_shift_eval_def
  by (rule Poly_Mapping.setsum_keys_plus_distrib)
     (simp_all add: ramified_coeff_mul_def laurent_comp_def fun_eq_iff algebra_simps)

lemma ramified_shift_eval_apply:
  "ramified_shift_eval l h a g = (\<Sum>j\<in>Poly_Mapping.keys a.
    Poly_Mapping.lookup a j * (ramified_shifted_Y l h ^^ j) g)"
proof -
  have "(\<Sum>j\<in>S. laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j))
      (ramified_shifted_Y l h ^^ j)) g =
    (\<Sum>j\<in>S. Poly_Mapping.lookup a j * (ramified_shifted_Y l h ^^ j) g)"
    if "finite S" for S
    using that by (induction S rule: finite_induct)
      (simp_all add: laurent_comp_def ramified_coeff_mul_def)
  then show ?thesis by (simp add: ramified_shift_eval_def)
qed

lemma ramified_shift_eval_expand:
  "finite S \<Longrightarrow> Poly_Mapping.keys a \<subseteq> S \<Longrightarrow>
   ramified_shift_eval l h a g =
    (\<Sum>j\<in>S. Poly_Mapping.lookup a j * (ramified_shifted_Y l h ^^ j) g)"
  unfolding ramified_shift_eval_apply
  by (rule sum.mono_neutral_cong_left)
     (auto simp: Poly_Mapping.in_keys_iff)

lemma ramified_shift_eval_smult:
  "ramified_shift_eval l h (ramified_pbw_smult c a) = normal_smult c (ramified_shift_eval l h a)"
proof (rule ext)
  fix g
  have "ramified_shift_eval l h (ramified_pbw_smult c a) g =
      (\<Sum>j\<in>Poly_Mapping.keys a.
        laurent_smult c (Poly_Mapping.lookup a j) * (ramified_shifted_Y l h ^^ j) g)"
    using ramified_shift_eval_expand[where S="Poly_Mapping.keys a"
      and a="ramified_pbw_smult c a" and l=l and h=h and g=g]
      ramified_pbw_smult_keys[of c a] by simp
  also have "\<dots> = laurent_smult c (\<Sum>j\<in>Poly_Mapping.keys a.
      Poly_Mapping.lookup a j * (ramified_shifted_Y l h ^^ j) g)"
    by (simp add: laurent_smult_as_multiplication sum_distrib_left mult.assoc)
  also have "\<dots> = normal_smult c (ramified_shift_eval l h a) g"
    by (simp only: normal_smult_def ramified_shift_eval_apply)
  finally show "ramified_shift_eval l h (ramified_pbw_smult c a) g =
      normal_smult c (ramified_shift_eval l h a) g" .
qed

lemma ramified_pbw_coeffs_add:
  assumes "0 < l" "T \<in> ramified_operator_algebra l" "U \<in> ramified_operator_algebra l"
  shows "ramified_pbw_coeffs l (T+U) = ramified_pbw_coeffs l T + ramified_pbw_coeffs l U"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: assms ramified_algebra_add ramified_normal_eval_add ramified_pbw_coeffs_eval)

lemma ramified_pbw_coeffs_smult:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
  shows "ramified_pbw_coeffs l (normal_smult c T) = ramified_pbw_smult c (ramified_pbw_coeffs l T)"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: assms ramified_algebra_smult ramified_normal_eval_smult
         ramified_pbw_coeffs_eval)

lemma ramified_shear_candidate_add:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (T+U) = ramified_shear_candidate l h T + ramified_shear_candidate l h U"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_add ramified_shift_eval_add)

lemma ramified_shear_candidate_smult:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (normal_smult c T) = normal_smult c (ramified_shear_candidate l h T)"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_smult ramified_shift_eval_smult)

definition ramified_shear_linear ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "ramified_shear_linear l h = ramified_shear_candidate l h"

lemma ramified_shear_linear_carrier:
  "ramified_shear_linear l h T \<in> ramified_operator_algebra l"
  by (simp add: ramified_shear_linear_def ramified_shear_candidate_mem)

lemma ramified_shear_linear_add:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_linear l h (T+U) = ramified_shear_linear l h T + ramified_shear_linear l h U"
  by (simp add: ramified_shear_linear_def ramified_shear_candidate_add)

lemma ramified_shear_linear_smult:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_linear l h (normal_smult c T) = normal_smult c (ramified_shear_linear l h T)"
  by (simp add: ramified_shear_linear_def ramified_shear_candidate_smult)

section \<open>Ramified Shear Intertwining\<close>

lemma ramified_normal_eval_sum:
  "finite S \<Longrightarrow> ramified_normal_eval l (\<Sum>j\<in>S. A j) =
   (\<Sum>j\<in>S. ramified_normal_eval l (A j))"
  by (induction S rule: finite_induct) (simp_all add: ramified_normal_eval_add)

lemma ramified_shift_eval_sum:
  "finite S \<Longrightarrow> ramified_shift_eval l h (\<Sum>j\<in>S. A j) =
   (\<Sum>j\<in>S. ramified_shift_eval l h (A j))"
  by (induction S rule: finite_induct) (simp_all add: ramified_shift_eval_add)

lemma laurent_comp_sum_left:
  "finite S \<Longrightarrow> laurent_comp (\<Sum>j\<in>S. A j) T =
   (\<Sum>j\<in>S. laurent_comp (A j) T)"
proof (induction S rule: finite_induct)
  case empty
  show ?case by (simp only: sum.empty laurent_comp_zero_left)
next
  case (insert j S)
  show ?case
    by (simp only: sum.insert[OF insert.hyps] laurent_comp_add_left insert.IH)
qed

lemma laurent_comp_sum_right:
  "finite S \<Longrightarrow> laurent_linear T \<Longrightarrow>
   laurent_comp T (\<Sum>j\<in>S. A j) = (\<Sum>j\<in>S. laurent_comp T (A j))"
  by (induction S rule: finite_induct)
     (simp_all add: laurent_comp_add_right laurent_comp_zero_right)

lemma ramified_pbw_smult_single:
  "ramified_pbw_smult c (Poly_Mapping.single j f) = Poly_Mapping.single j (laurent_smult c f)"
  by (rule poly_mapping_eqI)
     (simp add: Poly_Mapping.lookup_single when_def laurent_smult_as_multiplication)

lemma ramified_pbw_smult_sum:
  "ramified_pbw_smult c (\<Sum>j\<in>S. A j) = (\<Sum>j\<in>S. ramified_pbw_smult c (A j))"
  by (rule poly_mapping_eqI)
     (simp add: Poly_Mapping.lookup_sum laurent_smult_as_multiplication sum_distrib_left)

lemma ramified_pbw_smult_add:
  "ramified_pbw_smult c (a+b) = ramified_pbw_smult c a + ramified_pbw_smult c b"
  by (rule poly_mapping_eqI)
     (simp add: Poly_Mapping.lookup_add laurent_smult_as_multiplication algebra_simps)

lemma ramified_derivative_smult_law:
  "ramified_derivative l (laurent_smult c f) = laurent_smult c (ramified_derivative l f)"
  using ramified_derivative_linear[of l] unfolding laurent_linear_def by blast

lemma pbw_column_sum_expand:
  assumes "finite S" "Poly_Mapping.keys a \<subseteq> S"
    "\<And>j. F j 0 = 0"
  shows "(\<Sum>j\<in>Poly_Mapping.keys a. F j (Poly_Mapping.lookup a j)) =
    (\<Sum>j\<in>S. F j (Poly_Mapping.lookup a j))"
  by (rule sum.mono_neutral_cong_left)
     (use assms in \<open>auto simp: Poly_Mapping.in_keys_iff\<close>)

lemma pbw_column_sum_smult:
  fixes F :: "nat \<Rightarrow> ramified_laurent \<Rightarrow> ramified_pbw_coefficients"
  assumes zero: "\<And>j. F j 0 = 0"
    and scalar: "\<And>j f. F j (laurent_smult c f) = ramified_pbw_smult c (F j f)"
  shows "(\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_smult c a).
      F j (Poly_Mapping.lookup (ramified_pbw_smult c a) j)) =
    ramified_pbw_smult c (\<Sum>j\<in>Poly_Mapping.keys a. F j (Poly_Mapping.lookup a j))"
proof -
  have "(\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_smult c a).
      F j (Poly_Mapping.lookup (ramified_pbw_smult c a) j)) =
    (\<Sum>j\<in>Poly_Mapping.keys a. F j (laurent_smult c (Poly_Mapping.lookup a j)))"
    using pbw_column_sum_expand[where S="Poly_Mapping.keys a"
      and a="ramified_pbw_smult c a" and F=F]
      ramified_pbw_smult_keys[of c a] zero by simp
  then show ?thesis by (simp add: scalar ramified_pbw_smult_sum)
qed

definition ramified_coeff_left_linear ::
  "ramified_laurent \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_coeff_left_linear f a =
    (\<Sum>j\<in>Poly_Mapping.keys a. Poly_Mapping.single j (f * Poly_Mapping.lookup a j))"

lemma ramified_coeff_left_linear_single:
  "ramified_coeff_left_linear f (Poly_Mapping.single j g) = Poly_Mapping.single j (f*g)"
  by (cases "g = 0") (simp_all add: ramified_coeff_left_linear_def)

lemma ramified_coeff_left_linear_add:
  "ramified_coeff_left_linear f (a+b) = ramified_coeff_left_linear f a + ramified_coeff_left_linear f b"
  unfolding ramified_coeff_left_linear_def
  by (rule Poly_Mapping.setsum_keys_plus_distrib)
     (simp_all add: algebra_simps Poly_Mapping.single_add)

lemma ramified_coeff_left_linear_smult:
  "ramified_coeff_left_linear f (ramified_pbw_smult c a) =
   ramified_pbw_smult c (ramified_coeff_left_linear f a)"
  unfolding ramified_coeff_left_linear_def
  by (rule pbw_column_sum_smult)
     (simp_all add: ramified_pbw_smult_single laurent_smult_as_multiplication algebra_simps)

lemma ramified_coeff_mul_mul:
  "ramified_coeff_mul (f*g) = laurent_comp (ramified_coeff_mul f) (ramified_coeff_mul g)"
  by (rule ext) (simp add: ramified_coeff_mul_def laurent_comp_def mult.assoc)

lemma ramified_normal_eval_coeff_left:
  "ramified_normal_eval l (ramified_coeff_left_linear f a) =
   laurent_comp (ramified_coeff_mul f) (ramified_normal_eval l a)"
proof -
  have expanded: "ramified_normal_eval l (ramified_coeff_left_linear f a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (f * Poly_Mapping.lookup a j)) (ramified_derivative l ^^ j))"
    unfolding ramified_coeff_left_linear_def
    by (simp only: ramified_normal_eval_sum[OF Poly_Mapping.finite_keys]
        ramified_normal_eval_single)
  have "ramified_normal_eval l (ramified_coeff_left_linear f a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (f * Poly_Mapping.lookup a j)) (ramified_derivative l ^^ j))"
    by (rule expanded)
  also have "\<dots> = laurent_comp (ramified_coeff_mul f) (ramified_normal_eval l a)"
    by (simp only: ramified_normal_eval_def
        laurent_comp_sum_right[OF Poly_Mapping.finite_keys ramified_coeff_mul_linear]
        ramified_coeff_mul_mul laurent_comp_assoc)
  finally show ?thesis .
qed

lemma ramified_shift_eval_coeff_left:
  "ramified_shift_eval l h (ramified_coeff_left_linear f a) =
   laurent_comp (ramified_coeff_mul f) (ramified_shift_eval l h a)"
proof -
  have expanded: "ramified_shift_eval l h (ramified_coeff_left_linear f a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (f * Poly_Mapping.lookup a j)) (ramified_shifted_Y l h ^^ j))"
    unfolding ramified_coeff_left_linear_def
    by (simp only: ramified_shift_eval_sum[OF Poly_Mapping.finite_keys] ramified_shift_eval_single)
  have "ramified_shift_eval l h (ramified_coeff_left_linear f a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (f * Poly_Mapping.lookup a j)) (ramified_shifted_Y l h ^^ j))"
    by (rule expanded)
  also have "\<dots> = laurent_comp (ramified_coeff_mul f) (ramified_shift_eval l h a)"
    by (simp only: ramified_shift_eval_def
        laurent_comp_sum_right[OF Poly_Mapping.finite_keys ramified_coeff_mul_linear]
        ramified_coeff_mul_mul laurent_comp_assoc)
  finally show ?thesis .
qed

lemma ramified_pbw_coeffs_coeff_left:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_pbw_coeffs l (laurent_comp (ramified_coeff_gen l f) T) =
   ramified_coeff_left_linear f (ramified_pbw_coeffs l T)"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: ramified_coeff_gen_def ramified_algebra_comp
       coeff_mem_ramified_operator_algebra ramified_normal_eval_coeff_left ramified_pbw_coeffs_eval)

lemma ramified_shear_candidate_coeff_left:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (laurent_comp (ramified_coeff_gen l f) T) =
   laurent_comp (ramified_coeff_gen l f) (ramified_shear_candidate l h T)"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_coeff_left
      ramified_shift_eval_coeff_left ramified_coeff_gen_def
      ramified_pbw_coeffs_coeff_left[unfolded ramified_coeff_gen_def])

definition ramified_derivative_left_linear ::
  "nat \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_derivative_left_linear l a =
   (\<Sum>j\<in>Poly_Mapping.keys a.
     Poly_Mapping.single (j+1) (Poly_Mapping.lookup a j) +
     Poly_Mapping.single j (ramified_derivative l (Poly_Mapping.lookup a j)))"

lemma ramified_derivative_left_linear_single:
  "ramified_derivative_left_linear l (Poly_Mapping.single j f) =
   Poly_Mapping.single (j+1) f + Poly_Mapping.single j (ramified_derivative l f)"
  by (cases "f = 0") (simp_all add: ramified_derivative_left_linear_def
      laurent_linear_zero_apply ramified_derivative_linear)

lemma ramified_derivative_left_linear_add:
  "ramified_derivative_left_linear l (a+b) =
   ramified_derivative_left_linear l a + ramified_derivative_left_linear l b"
  unfolding ramified_derivative_left_linear_def
  by (rule Poly_Mapping.setsum_keys_plus_distrib)
     (simp_all add: ramified_derivative_linear[unfolded laurent_linear_def]
       laurent_linear_zero_apply ramified_derivative_linear Poly_Mapping.single_add algebra_simps)

lemma ramified_derivative_left_linear_smult:
  "ramified_derivative_left_linear l (ramified_pbw_smult c a) =
   ramified_pbw_smult c (ramified_derivative_left_linear l a)"
  unfolding ramified_derivative_left_linear_def
  by (rule pbw_column_sum_smult)
     (simp_all add: ramified_pbw_smult_add ramified_pbw_smult_single
       ramified_derivative_smult_law laurent_linear_zero_apply ramified_derivative_linear)

lemma laurent_comp_funpow_Suc:
  "laurent_comp T (T ^^ j) = (T ^^ (j+1))"
  by (simp add: laurent_comp_def funpow.simps comp_def)

lemma ramified_normal_eval_derivative_left:
  "ramified_normal_eval l (ramified_derivative_left_linear l a) =
   laurent_comp (ramified_derivative l) (ramified_normal_eval l a)"
proof -
  have atom: "laurent_comp (ramified_derivative l)
      (laurent_comp (ramified_coeff_mul f) (ramified_derivative l ^^ j)) =
    laurent_comp (ramified_coeff_mul f) (ramified_derivative l ^^ (j+1)) +
      laurent_comp (ramified_coeff_mul (ramified_derivative l f)) (ramified_derivative l ^^ j)"
    for f j
    by (simp only: laurent_comp_assoc[symmetric] ramified_normal_order laurent_comp_add_left;
        simp only: laurent_comp_assoc laurent_comp_funpow_Suc)
  have expanded: "ramified_normal_eval l (ramified_derivative_left_linear l a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j)) (ramified_derivative l ^^ (j+1)) +
      laurent_comp (ramified_coeff_mul (ramified_derivative l (Poly_Mapping.lookup a j))) (ramified_derivative l ^^ j))"
    unfolding ramified_derivative_left_linear_def
    by (simp only: ramified_normal_eval_sum[OF Poly_Mapping.finite_keys]
        ramified_normal_eval_add ramified_normal_eval_single)
  have "ramified_normal_eval l (ramified_derivative_left_linear l a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j)) (ramified_derivative l ^^ (j+1)) +
      laurent_comp (ramified_coeff_mul (ramified_derivative l (Poly_Mapping.lookup a j))) (ramified_derivative l ^^ j))"
    by (rule expanded)
  also have "\<dots> = laurent_comp (ramified_derivative l) (ramified_normal_eval l a)"
    by (simp only: ramified_normal_eval_def
        laurent_comp_sum_right[OF Poly_Mapping.finite_keys ramified_derivative_linear] atom)
  finally show ?thesis .
qed

lemma ramified_shift_eval_derivative_left:
  "ramified_shift_eval l h (ramified_derivative_left_linear l a) =
   laurent_comp (ramified_shifted_Y l h) (ramified_shift_eval l h a)"
proof -
  have atom: "laurent_comp (ramified_shifted_Y l h)
      (laurent_comp (ramified_coeff_mul f) (ramified_shifted_Y l h ^^ j)) =
    laurent_comp (ramified_coeff_mul f) (ramified_shifted_Y l h ^^ (j+1)) +
      laurent_comp (ramified_coeff_mul (ramified_derivative l f)) (ramified_shifted_Y l h ^^ j)"
    for f j
    by (simp only: laurent_comp_assoc[symmetric] ramified_shifted_Y_normal_order
        laurent_comp_add_left;
        simp only: laurent_comp_assoc laurent_comp_funpow_Suc)
  have expanded: "ramified_shift_eval l h (ramified_derivative_left_linear l a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j)) (ramified_shifted_Y l h ^^ (j+1)) +
      laurent_comp (ramified_coeff_mul (ramified_derivative l (Poly_Mapping.lookup a j))) (ramified_shifted_Y l h ^^ j))"
    unfolding ramified_derivative_left_linear_def
    by (simp only: ramified_shift_eval_sum[OF Poly_Mapping.finite_keys]
        ramified_shift_eval_add ramified_shift_eval_single)
  have "ramified_shift_eval l h (ramified_derivative_left_linear l a) =
    (\<Sum>j\<in>Poly_Mapping.keys a.
      laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j)) (ramified_shifted_Y l h ^^ (j+1)) +
      laurent_comp (ramified_coeff_mul (ramified_derivative l (Poly_Mapping.lookup a j))) (ramified_shifted_Y l h ^^ j))"
    by (rule expanded)
  also have "\<dots> = laurent_comp (ramified_shifted_Y l h) (ramified_shift_eval l h a)"
    by (simp only: ramified_shift_eval_def
        laurent_comp_sum_right[OF Poly_Mapping.finite_keys ramified_shifted_Y_linear] atom)
  finally show ?thesis .
qed

lemma ramified_pbw_coeffs_derivative_left:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_pbw_coeffs l (laurent_comp (ramified_Y_gen l) T) =
   ramified_derivative_left_linear l (ramified_pbw_coeffs l T)"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: ramified_Y_gen_def ramified_algebra_comp
       derivative_mem_ramified_operator_algebra ramified_normal_eval_derivative_left ramified_pbw_coeffs_eval)

lemma ramified_shear_candidate_derivative_left:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (laurent_comp (ramified_Y_gen l) T) =
   laurent_comp (ramified_shifted_Y l h) (ramified_shear_candidate l h T)"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_derivative_left
      ramified_shift_eval_derivative_left)

section \<open>Ramified Shear Automorphism\<close>

lemma laurent_comp_diff_left:
  "laurent_comp (T-U) V = laurent_comp T V - laurent_comp U V"
  by (rule ext) (simp add: laurent_comp_def)

lemma ramified_shear_candidate_zero_operator:
  "0 < l \<Longrightarrow> ramified_shear_candidate l h 0 = 0"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_zero)

lemma ramified_pbw_coeffs_diff:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_pbw_coeffs l (T-U) = ramified_pbw_coeffs l T - ramified_pbw_coeffs l U"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: ramified_algebra_diff ramified_normal_eval_sub ramified_pbw_coeffs_eval)

lemma ramified_shift_eval_diff:
  "ramified_shift_eval l h (a-b) = ramified_shift_eval l h a - ramified_shift_eval l h b"
proof -
  have "ramified_shift_eval l h (a-b) + ramified_shift_eval l h b = ramified_shift_eval l h a"
    using ramified_shift_eval_add[of l h "a-b" b] by simp
  then show ?thesis by (simp add: eq_diff_eq)
qed

lemma ramified_shear_candidate_diff:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (T-U) = ramified_shear_candidate l h T - ramified_shear_candidate l h U"
  by (simp add: ramified_shear_candidate_def ramified_pbw_coeffs_diff ramified_shift_eval_diff)

lemma ramified_shear_candidate_one:
  "0 < l \<Longrightarrow> ramified_shear_candidate l h id = id"
  using ramified_shear_candidate_coeff_gen[where f=1]
  by (simp add: ramified_coeff_gen_def ramified_coeff_mul_one)

lemma ramified_shear_candidate_algebra_map:
  "0 < l \<Longrightarrow> ramified_shear_candidate l h (laurent_scalar c) = laurent_scalar c"
  using ramified_shear_candidate_coeff_gen[where f="Poly_Mapping.single 0 c"]
  by (simp add: ramified_coeff_gen_def ramified_coeff_mul_C)

definition ramified_shifted_Y_gen ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator" where
  "ramified_shifted_Y_gen l h = ramified_shifted_Y l h"

lemma ramified_shifted_Y_gen_carrier:
  "ramified_shifted_Y_gen l h \<in> ramified_operator_algebra l"
  by (simp add: ramified_shifted_Y_gen_def ramified_shifted_Y_mem)

lemma ramified_shear_candidate_Y_gen_sub:
  "0 < l \<Longrightarrow> ramified_shear_candidate l h (ramified_Y_gen l) = ramified_shifted_Y_gen l h"
  by (simp add: ramified_shifted_Y_gen_def ramified_shear_candidate_Y_gen)

lemma ramified_shear_candidate_derivative_left_sub:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (laurent_comp (ramified_Y_gen l) T) =
   laurent_comp (ramified_shifted_Y_gen l h) (ramified_shear_candidate l h T)"
  by (simp add: ramified_shifted_Y_gen_def ramified_shear_candidate_derivative_left)

lemma laurent_scalar_comp:
  "laurent_comp (laurent_scalar c) T = normal_smult c T"
  by (simp add: laurent_scalar_def laurent_comp_def normal_smult_def)

lemma ramified_shear_candidate_mul_aux:
  assumes positive: "0 < l" and T: "T \<in> ramified_operator_algebra l"
  shows "\<forall>U\<in>ramified_operator_algebra l.
    ramified_shear_candidate l h (laurent_comp T U) =
    laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h U)"
  using T[unfolded ramified_operator_algebra_def]
proof (induction rule: laurent_adjoin.induct)
  case (generator T)
  show ?case
  proof (intro ballI)
    fix U assume U: "U \<in> ramified_operator_algebra l"
    from generator.hyps consider f where "T = ramified_coeff_mul f" |
      "T = ramified_derivative l" by auto
    then show "ramified_shear_candidate l h (laurent_comp T U) =
      laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h U)"
    proof cases
      case (1 f)
      show ?thesis using ramified_shear_candidate_coeff_left[OF positive U, of h f]
        ramified_shear_candidate_coeff_gen[OF positive, of h f]
        by (simp add: 1 ramified_coeff_gen_def)
    next
      case 2
      show ?thesis using ramified_shear_candidate_derivative_left[OF positive U, of h]
        ramified_shear_candidate_Y_gen[OF positive, of h]
        by (simp add: 2 ramified_Y_gen_def)
    qed
  qed
next
  case (scalar c)
  show ?case
    by (simp add: laurent_scalar_comp ramified_shear_candidate_smult[OF positive]
        ramified_shear_candidate_algebra_map[OF positive])
next
  case (add T U)
  have TM: "T \<in> ramified_operator_algebra l" and UM: "U \<in> ramified_operator_algebra l"
    using add.hyps unfolding ramified_operator_algebra_def by blast+
  show ?case
  proof (intro ballI)
    fix V assume VM: "V \<in> ramified_operator_algebra l"
    have TI: "ramified_shear_candidate l h (laurent_comp T V) =
      laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h V)"
      using add.IH(1) VM by blast
    have UI: "ramified_shear_candidate l h (laurent_comp U V) =
      laurent_comp (ramified_shear_candidate l h U) (ramified_shear_candidate l h V)"
      using add.IH(2) VM by blast
    show "ramified_shear_candidate l h (laurent_comp (T+U) V) =
      laurent_comp (ramified_shear_candidate l h (T+U)) (ramified_shear_candidate l h V)"
      by (simp add: laurent_comp_add_left ramified_shear_candidate_add[OF positive]
          ramified_algebra_comp TM UM VM TI UI)
  qed
next
  case (diff T U)
  have TM: "T \<in> ramified_operator_algebra l" and UM: "U \<in> ramified_operator_algebra l"
    using diff.hyps unfolding ramified_operator_algebra_def by blast+
  show ?case
  proof (intro ballI)
    fix V assume VM: "V \<in> ramified_operator_algebra l"
    have TI: "ramified_shear_candidate l h (laurent_comp T V) =
      laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h V)"
      using diff.IH(1) VM by blast
    have UI: "ramified_shear_candidate l h (laurent_comp U V) =
      laurent_comp (ramified_shear_candidate l h U) (ramified_shear_candidate l h V)"
      using diff.IH(2) VM by blast
    show "ramified_shear_candidate l h (laurent_comp (T-U) V) =
      laurent_comp (ramified_shear_candidate l h (T-U)) (ramified_shear_candidate l h V)"
      by (simp add: laurent_comp_diff_left ramified_shear_candidate_diff[OF positive]
          ramified_algebra_comp TM UM VM TI UI)
  qed
next
  case (comp T U)
  have TM: "T \<in> ramified_operator_algebra l" and UM: "U \<in> ramified_operator_algebra l"
    using comp.hyps unfolding ramified_operator_algebra_def by blast+
  show ?case
  proof (intro ballI)
    fix V assume VM: "V \<in> ramified_operator_algebra l"
    have UV: "laurent_comp U V \<in> ramified_operator_algebra l"
      by (rule ramified_algebra_comp[OF UM VM])
    have TI: "ramified_shear_candidate l h (laurent_comp T (laurent_comp U V)) =
      laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h (laurent_comp U V))"
      using comp.IH(1) UV by blast
    have UI: "ramified_shear_candidate l h (laurent_comp U V) =
      laurent_comp (ramified_shear_candidate l h U) (ramified_shear_candidate l h V)"
      using comp.IH(2) VM by blast
    have TU: "ramified_shear_candidate l h (laurent_comp T U) =
      laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h U)"
      using comp.IH(1) UM by blast
    show "ramified_shear_candidate l h (laurent_comp (laurent_comp T U) V) =
      laurent_comp (ramified_shear_candidate l h (laurent_comp T U)) (ramified_shear_candidate l h V)"
      by (simp add: laurent_comp_assoc TI UI TU)
  qed
qed

theorem ramified_shear_candidate_mul:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow> U \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_candidate l h (laurent_comp T U) =
   laurent_comp (ramified_shear_candidate l h T) (ramified_shear_candidate l h U)"
  using ramified_shear_candidate_mul_aux by blast

definition ramified_alg_hom_on ::
  "nat \<Rightarrow> (laurent_operator \<Rightarrow> laurent_operator) \<Rightarrow> bool" where
  "ramified_alg_hom_on l F \<longleftrightarrow>
    (\<forall>T\<in>ramified_operator_algebra l. F T \<in> ramified_operator_algebra l) \<and>
    (\<forall>c. F (laurent_scalar c) = laurent_scalar c) \<and>
    (\<forall>T\<in>ramified_operator_algebra l. \<forall>U\<in>ramified_operator_algebra l.
      F (T+U) = F T + F U \<and> F (T-U) = F T - F U \<and>
      F (laurent_comp T U) = laurent_comp (F T) (F U))"

definition ramified_shear_hom ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "ramified_shear_hom l h = ramified_shear_candidate l h"

lemma ramified_shear_hom_carrier:
  "0 < l \<Longrightarrow> ramified_alg_hom_on l (ramified_shear_hom l h)"
  by (auto simp: ramified_alg_hom_on_def ramified_shear_hom_def
      intro: ramified_shear_candidate_mem ramified_shear_candidate_algebra_map
      ramified_shear_candidate_add ramified_shear_candidate_diff ramified_shear_candidate_mul)

lemma ramified_alg_hom_ext:
  assumes F: "ramified_alg_hom_on l F" and G: "ramified_alg_hom_on l G"
    and coeff: "\<And>f. F (ramified_coeff_gen l f) = G (ramified_coeff_gen l f)"
    and Y: "F (ramified_Y_gen l) = G (ramified_Y_gen l)"
    and T: "T \<in> ramified_operator_algebra l"
  shows "F T = G T"
  using T[unfolded ramified_operator_algebra_def]
  by (induction rule: laurent_adjoin.induct)
     (use F G coeff Y in \<open>auto simp only: ramified_alg_hom_on_def
       ramified_operator_algebra_def ramified_coeff_gen_def ramified_Y_gen_def\<close>)

lemma ramified_shifted_Y_gen_eq_add:
  "ramified_shifted_Y_gen l h = ramified_Y_gen l + ramified_coeff_gen l h"
  by (simp add: ramified_shifted_Y_gen_def ramified_shifted_Y_def ramified_Y_gen_def
      ramified_coeff_gen_def)

lemma ramified_coeff_gen_neg:
  "ramified_coeff_gen l (-h) = -ramified_coeff_gen l h"
  by (rule ext) (simp add: ramified_coeff_gen_def ramified_coeff_mul_def)

lemma ramified_shear_hom_inverse_on_Y:
  assumes positive: "0 < l"
  shows "ramified_shear_hom l (-h) (ramified_shear_hom l h (ramified_Y_gen l)) =
   ramified_Y_gen l"
proof -
  have YM: "ramified_Y_gen l \<in> ramified_operator_algebra l"
    by (simp add: ramified_Y_gen_def derivative_mem_ramified_operator_algebra)
  have CM: "ramified_coeff_gen l h \<in> ramified_operator_algebra l"
    by (simp add: ramified_coeff_gen_def coeff_mem_ramified_operator_algebra)
  show ?thesis
    unfolding ramified_shear_hom_def
    by (simp only: ramified_shear_candidate_Y_gen_sub[OF positive]
        ramified_shifted_Y_gen_eq_add ramified_shear_candidate_add[OF positive YM CM]
        ramified_shear_candidate_coeff_gen[OF positive] ramified_coeff_gen_neg)
       simp
qed

lemma ramified_alg_hom_comp:
  "ramified_alg_hom_on l F \<Longrightarrow> ramified_alg_hom_on l G \<Longrightarrow>
   ramified_alg_hom_on l (F \<circ> G)"
  by (auto simp: ramified_alg_hom_on_def)

lemma ramified_alg_hom_id: "ramified_alg_hom_on l id"
  by (simp add: ramified_alg_hom_on_def)

lemma ramified_shear_hom_inverse_left:
  assumes "0 < l" "T \<in> ramified_operator_algebra l"
  shows "ramified_shear_hom l (-h) (ramified_shear_hom l h T) = T"
proof -
  have "((ramified_shear_hom l (-h)) \<circ> ramified_shear_hom l h) T = id T"
  proof (rule ramified_alg_hom_ext[
      where F="ramified_shear_hom l (-h) \<circ> ramified_shear_hom l h" and G=id and l=l])
    show "ramified_alg_hom_on l (ramified_shear_hom l (-h) \<circ> ramified_shear_hom l h)"
      by (intro ramified_alg_hom_comp ramified_shear_hom_carrier assms(1))
    show "ramified_alg_hom_on l id" by (rule ramified_alg_hom_id)
    show "\<And>f. (ramified_shear_hom l (-h) \<circ> ramified_shear_hom l h) (ramified_coeff_gen l f) =
        id (ramified_coeff_gen l f)"
      by (simp only: comp_apply id_apply ramified_shear_hom_def
          ramified_shear_candidate_coeff_gen[OF assms(1)])
    show "(ramified_shear_hom l (-h) \<circ> ramified_shear_hom l h) (ramified_Y_gen l) =
        id (ramified_Y_gen l)"
      using ramified_shear_hom_inverse_on_Y[OF assms(1)] by simp
    show "T \<in> ramified_operator_algebra l" by (rule assms(2))
  qed
  then show ?thesis by simp
qed

lemma ramified_shear_hom_inverse_right:
  "0 < l \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   ramified_shear_hom l h (ramified_shear_hom l (-h) T) = T"
  using ramified_shear_hom_inverse_left[where h="-h"] by simp

definition ramified_alg_aut_on ::
  "nat \<Rightarrow> (laurent_operator \<Rightarrow> laurent_operator) \<Rightarrow>
    (laurent_operator \<Rightarrow> laurent_operator) \<Rightarrow> bool" where
  "ramified_alg_aut_on l F G \<longleftrightarrow>
    ramified_alg_hom_on l F \<and> ramified_alg_hom_on l G \<and>
    (\<forall>T\<in>ramified_operator_algebra l. G (F T) = T \<and> F (G T) = T)"

definition ramified_shear_aut ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow>
    (laurent_operator \<Rightarrow> laurent_operator) \<times> (laurent_operator \<Rightarrow> laurent_operator)" where
  "ramified_shear_aut l h = (ramified_shear_hom l h, ramified_shear_hom l (-h))"

theorem ramified_shear_aut_carrier:
  "0 < l \<Longrightarrow> ramified_alg_aut_on l (fst (ramified_shear_aut l h)) (snd (ramified_shear_aut l h))"
  by (simp add: ramified_shear_aut_def ramified_alg_aut_on_def ramified_shear_hom_carrier
      ramified_shear_hom_inverse_left ramified_shear_hom_inverse_right)

end
