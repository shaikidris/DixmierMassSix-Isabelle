theory Ramified_Laurent_Operators
  imports "HOL-Library.Poly_Mapping" "HOL-Computational_Algebra.Polynomial"
    "HOL-Library.Function_Algebras"
begin

text \<open>Finite integer-exponent Laurent polynomials over complex, ramified derivatives,
Leibniz rule, commutators, derivations, and ramified operator normal forms.\<close>

section \<open>Ramified Laurent Core\<close>

text \<open>Finite integer-exponent Laurent polynomials over the actual complex
field. Multiplication is the native additive-exponent convolution. The parameter
l is natural and may be zero: complex division is total, as in the Lean source.\<close>

type_synonym ramified_laurent = "(int, complex) poly_mapping"
type_synonym laurent_operator = "ramified_laurent \<Rightarrow> ramified_laurent"

definition laurent_T :: "int \<Rightarrow> ramified_laurent" where
  "laurent_T n = Poly_Mapping.single n 1"

definition laurent_smult :: "complex \<Rightarrow> ramified_laurent \<Rightarrow> ramified_laurent" where
  "laurent_smult c f = Poly_Mapping.map ((*) c) f"

definition laurent_linear :: "laurent_operator \<Rightarrow> bool" where
  "laurent_linear F \<longleftrightarrow>
    (\<forall>f g. F (f + g) = F f + F g) \<and>
    (\<forall>c f. F (laurent_smult c f) = laurent_smult c (F f))"

definition ramified_derivative :: "nat \<Rightarrow> laurent_operator" where
  "ramified_derivative l f =
    (\<Sum>n\<in>Poly_Mapping.keys f.
      Poly_Mapping.single (n - int l)
        (((of_int n :: complex) / of_nat l) * Poly_Mapping.lookup f n))"

lemma laurent_smult_lookup [simp]:
  "Poly_Mapping.lookup (laurent_smult c f) n = c * Poly_Mapping.lookup f n"
  by (simp add: laurent_smult_def Poly_Mapping.map.rep_eq when_def)

lemma laurent_smult_single:
  "laurent_smult c (Poly_Mapping.single n a) = Poly_Mapping.single n (c * a)"
  by (simp add: laurent_smult_def)

lemma laurent_smult_as_multiplication:
  "laurent_smult c f = Poly_Mapping.single 0 c * f"
  by (simp add: laurent_smult_def Poly_Mapping.mult_map_scale_conv_mult)

lemma laurent_T_mult:
  "laurent_T m * laurent_T n = laurent_T (m + n)"
  by (simp add: laurent_T_def Poly_Mapping.mult_single)

lemma ramified_derivative_lookup:
  "Poly_Mapping.lookup (ramified_derivative l f) k =
    ((of_int (k + int l) :: complex) / of_nat l) *
      Poly_Mapping.lookup f (k + int l)"
proof -
  have shift: "n - int l = k \<longleftrightarrow> n = k + int l" for n :: int
    by arith
  show ?thesis
    by (auto simp: ramified_derivative_def Poly_Mapping.lookup_sum
      Poly_Mapping.lookup_single when_def shift Poly_Mapping.in_keys_iff)
qed

lemma ramified_derivative_support:
  "Poly_Mapping.keys (ramified_derivative l f) \<subseteq>
    (\<lambda>n. n - int l) ` Poly_Mapping.keys f"
proof
  fix k assume "k \<in> Poly_Mapping.keys (ramified_derivative l f)"
  then have "k + int l \<in> Poly_Mapping.keys f"
    by (auto simp: Poly_Mapping.in_keys_iff ramified_derivative_lookup)
  then show "k \<in> (\<lambda>n. n - int l) ` Poly_Mapping.keys f"
    by (force intro!: image_eqI[where x="k + int l"])
qed

lemma ramified_derivative_shift_finite:
  "finite ((\<lambda>n. n - int l) ` Poly_Mapping.keys f)"
  by simp

lemma ramified_derivative_zero [simp]: "ramified_derivative l 0 = 0"
  by (simp add: ramified_derivative_def)

lemma ramified_derivative_add:
  "ramified_derivative l (f + g) = ramified_derivative l f + ramified_derivative l g"
  by (rule poly_mapping_eqI)
     (simp add: ramified_derivative_lookup Poly_Mapping.lookup_add algebra_simps)

lemma ramified_derivative_smult:
  "ramified_derivative l (laurent_smult c f) =
    laurent_smult c (ramified_derivative l f)"
  by (rule poly_mapping_eqI)
     (simp add: ramified_derivative_lookup algebra_simps)

lemma ramified_derivative_linear:
  "laurent_linear (ramified_derivative l)"
  by (simp add: laurent_linear_def ramified_derivative_add ramified_derivative_smult)

lemma ramified_derivative_single:
  "ramified_derivative l (Poly_Mapping.single n c) =
    laurent_smult (((of_int n :: complex) / of_nat l) * c)
      (laurent_T (n - int l))"
  by (cases "c = 0")
     (simp_all add: ramified_derivative_def laurent_T_def laurent_smult_single)

lemma ramified_derivative_T:
  "ramified_derivative l (laurent_T n) =
    laurent_smult ((of_int n :: complex) / of_nat l) (laurent_T (n - int l))"
  using ramified_derivative_single[of l n 1]
  by (simp add: laurent_T_def)

lemma ramified_derivative_zero_parameter:
  "ramified_derivative 0 f = 0"
  by (rule poly_mapping_eqI) (simp add: ramified_derivative_lookup)

section \<open>Ramified Laurent Leibniz\<close>

lemma laurent_single_expansion:
  "f = (\<Sum>n\<in>Poly_Mapping.keys f. Poly_Mapping.single n (Poly_Mapping.lookup f n))"
  for f :: ramified_laurent
  by (rule poly_mapping_eqI)
     (simp add: Poly_Mapping.lookup_sum Poly_Mapping.lookup_single when_def
       sum.delta Poly_Mapping.in_keys_iff)

lemma laurent_induct [case_names zero add single]:
  assumes zero: "P 0"
    and add: "\<And>f g. P f \<Longrightarrow> P g \<Longrightarrow> P (f + g)"
    and single: "\<And>n c. P (Poly_Mapping.single n c)"
  shows "P (f :: ramified_laurent)"
proof -
  have "P (\<Sum>n\<in>S. Poly_Mapping.single n (Poly_Mapping.lookup f n))" if "finite S" for S
    using that by (induction S rule: finite_induct) (auto intro: zero add single)
  then show ?thesis by (subst laurent_single_expansion) simp
qed

lemma ramified_derivative_single_coefficient:
  "ramified_derivative l (Poly_Mapping.single n c) =
    Poly_Mapping.single (n - int l) (((of_int n :: complex) / of_nat l) * c)"
  by (simp only: ramified_derivative_single laurent_T_def laurent_smult_single mult_1_right)

lemma ramified_derivative_single_product:
  "ramified_derivative l (Poly_Mapping.single m c * Poly_Mapping.single n d) =
    ramified_derivative l (Poly_Mapping.single m c) * Poly_Mapping.single n d +
    Poly_Mapping.single m c * ramified_derivative l (Poly_Mapping.single n d)"
  by (simp only: Poly_Mapping.mult_single ramified_derivative_single_coefficient)
     (simp add: algebra_simps add_divide_distrib Poly_Mapping.single_add [symmetric])

lemma ramified_derivative_mul:
  "ramified_derivative l (f * g) =
    ramified_derivative l f * g + f * ramified_derivative l g"
proof (induction f rule: laurent_induct)
  case zero
  then show ?case by simp
next
  case (add f h)
  then show ?case by (simp add: ramified_derivative_add algebra_simps)
next
  case (single n c)
  show ?case
  proof (induction g rule: laurent_induct)
    case zero
    then show ?case by simp
  next
    case (add g h)
    then show ?case by (simp add: ramified_derivative_add algebra_simps)
  next
    case (single m d)
    then show ?case by (rule ramified_derivative_single_product)
  qed
qed

lemma ramified_derivative_T_mul:
  "ramified_derivative l (laurent_T m * g) =
    ramified_derivative l (laurent_T m) * g + laurent_T m * ramified_derivative l g"
  by (rule ramified_derivative_mul)

lemma ramified_derivative_T_mul_T:
  "ramified_derivative l (laurent_T m * laurent_T n) =
    ramified_derivative l (laurent_T m) * laurent_T n +
    laurent_T m * ramified_derivative l (laurent_T n)"
  by (rule ramified_derivative_mul)

section \<open>Ramified Laurent Commutator\<close>

text \<open>The explicit linearity carrier gives the exact complex-linear
endomorphisms. Multiplication of operators below is named composition, never
the pointwise multiplication of the ambient function type.\<close>

definition laurent_comp :: "laurent_operator \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "laurent_comp F G = (\<lambda>f. F (G f))"

definition ramified_X :: "nat \<Rightarrow> laurent_operator" where
  "ramified_X l f = laurent_T (int l) * f"

lemma laurent_smult_diff:
  "laurent_smult c (f - g) = laurent_smult c f - laurent_smult c g"
  by (simp add: laurent_smult_as_multiplication algebra_simps)

lemma laurent_linear_id: "laurent_linear id"
  by (simp add: laurent_linear_def)

lemma laurent_linear_comp:
  "laurent_linear F \<Longrightarrow> laurent_linear G \<Longrightarrow> laurent_linear (laurent_comp F G)"
  by (auto simp: laurent_linear_def laurent_comp_def)

lemma laurent_linear_diff:
  "laurent_linear F \<Longrightarrow> laurent_linear G \<Longrightarrow> laurent_linear (F - G)"
  by (auto simp: laurent_linear_def laurent_smult_diff algebra_simps)

lemma ramified_X_linear:
  "laurent_linear (ramified_X l)"
  by (simp add: laurent_linear_def ramified_X_def laurent_smult_as_multiplication algebra_simps)

lemma ramified_derivative_X_unit:
  assumes "0 < l"
  shows "ramified_derivative l (laurent_T (int l)) = 1"
proof -
  have nz: "(of_nat l :: complex) \<noteq> 0" using assms by simp
  show ?thesis
    by (subst ramified_derivative_T)
       (simp add: laurent_smult_as_multiplication laurent_T_def nz assms)
qed

lemma ramified_derivative_X_comm_all:
  assumes "0 < l"
  shows "ramified_derivative l (laurent_T (int l) * f) -
    laurent_T (int l) * ramified_derivative l f = f"
  by (simp add: ramified_derivative_mul ramified_derivative_X_unit[OF assms])

lemma ramified_derivative_X_comm:
  assumes "0 < l"
  shows "ramified_derivative l (laurent_T (int l) * laurent_T n) -
    laurent_T (int l) * ramified_derivative l (laurent_T n) = laurent_T n"
  by (rule ramified_derivative_X_comm_all[OF assms])

lemma ramified_end_comm:
  assumes "0 < l"
  shows "laurent_comp (ramified_derivative l) (ramified_X l) -
    laurent_comp (ramified_X l) (ramified_derivative l) = id"
  by (rule ext)
     (simp add: laurent_comp_def ramified_X_def ramified_derivative_X_comm_all[OF assms])

lemma ramified_end_comm_linear:
  "laurent_linear (laurent_comp (ramified_derivative l) (ramified_X l) -
    laurent_comp (ramified_X l) (ramified_derivative l))"
  by (intro laurent_linear_diff laurent_linear_comp
      ramified_derivative_linear ramified_X_linear)

section \<open>Ramified Derivation\<close>

text \<open>The exact carrier of complex-linear Laurent derivations. The
named package below has the existing derivative as its underlying map.\<close>

definition laurent_derivation :: "laurent_operator \<Rightarrow> bool" where
  "laurent_derivation D \<longleftrightarrow> laurent_linear D \<and>
    (\<forall>f g. D (f * g) = D f * g + f * D g)"

definition ramified_derivation :: "nat \<Rightarrow> laurent_operator" where
  "ramified_derivation l = ramified_derivative l"

lemma ramified_derivation_carrier:
  "laurent_derivation (ramified_derivation l)"
  by (simp add: laurent_derivation_def ramified_derivation_def
      ramified_derivative_linear ramified_derivative_mul)

lemma ramified_derivation_apply:
  "ramified_derivation l f = ramified_derivative l f"
  by (simp add: ramified_derivation_def)

definition ramified_coeff_mul :: "ramified_laurent \<Rightarrow> laurent_operator" where
  "ramified_coeff_mul f g = f * g"

lemma ramified_coeff_mul_linear:
  "laurent_linear (ramified_coeff_mul f)"
  by (simp add: laurent_linear_def ramified_coeff_mul_def
      laurent_smult_as_multiplication algebra_simps)

lemma ramified_derivative_coeff_comm:
  "laurent_comp (ramified_derivative l) (ramified_coeff_mul f) -
    laurent_comp (ramified_coeff_mul f) (ramified_derivative l) =
    ramified_coeff_mul (ramified_derivative l f)"
  by (rule ext)
     (simp add: laurent_comp_def ramified_coeff_mul_def ramified_derivative_mul)

section \<open>Ramified Operator\<close>

text \<open>The scalar embedding sends a complex number to its scalar
identity map. The generated subalgebra lives inside the explicit linear
carrier. Its multiplication is named composition throughout.\<close>

definition laurent_scalar :: "complex \<Rightarrow> laurent_operator" where
  "laurent_scalar c f = laurent_smult c f"

lemma laurent_smult_add:
  "laurent_smult c (f + g) = laurent_smult c f + laurent_smult c g"
  by (simp add: laurent_smult_as_multiplication algebra_simps)

lemma laurent_linear_add:
  "laurent_linear F \<Longrightarrow> laurent_linear G \<Longrightarrow> laurent_linear (F + G)"
  by (auto simp: laurent_linear_def laurent_smult_add algebra_simps)

lemma laurent_linear_scalar:
  "laurent_linear (laurent_scalar c)"
  by (simp add: laurent_linear_def laurent_scalar_def
      laurent_smult_as_multiplication algebra_simps)

lemma laurent_scalar_zero: "laurent_scalar 0 = 0"
  by (rule ext) (simp add: laurent_scalar_def laurent_smult_as_multiplication)

lemma laurent_scalar_one: "laurent_scalar 1 = id"
  by (rule ext) (simp add: laurent_scalar_def laurent_smult_as_multiplication)

inductive_set laurent_adjoin :: "laurent_operator set \<Rightarrow> laurent_operator set"
  for G where
  generator: "T \<in> G \<Longrightarrow> T \<in> laurent_adjoin G"
| scalar: "laurent_scalar c \<in> laurent_adjoin G"
| add: "T \<in> laurent_adjoin G \<Longrightarrow> U \<in> laurent_adjoin G \<Longrightarrow> T + U \<in> laurent_adjoin G"
| diff: "T \<in> laurent_adjoin G \<Longrightarrow> U \<in> laurent_adjoin G \<Longrightarrow> T - U \<in> laurent_adjoin G"
| comp: "T \<in> laurent_adjoin G \<Longrightarrow> U \<in> laurent_adjoin G \<Longrightarrow> laurent_comp T U \<in> laurent_adjoin G"

definition laurent_subalgebra :: "laurent_operator set \<Rightarrow> bool" where
  "laurent_subalgebra A \<longleftrightarrow>
    (\<forall>T\<in>A. laurent_linear T) \<and>
    (\<forall>c. laurent_scalar c \<in> A) \<and>
    (\<forall>T\<in>A. \<forall>U\<in>A. T + U \<in> A \<and> T - U \<in> A \<and> laurent_comp T U \<in> A)"

lemma laurent_adjoin_linear:
  assumes "\<And>T. T \<in> G \<Longrightarrow> laurent_linear T" "T \<in> laurent_adjoin G"
  shows "laurent_linear T"
  using assms(2) by (induction rule: laurent_adjoin.induct)
    (blast intro: assms(1) laurent_linear_scalar laurent_linear_add laurent_linear_diff laurent_linear_comp)+

lemma laurent_adjoin_subalgebra:
  "(\<And>T. T \<in> G \<Longrightarrow> laurent_linear T) \<Longrightarrow> laurent_subalgebra (laurent_adjoin G)"
  by (auto simp: laurent_subalgebra_def intro: laurent_adjoin_linear laurent_adjoin.intros)

lemma laurent_adjoin_least:
  assumes "G \<subseteq> A" "laurent_subalgebra A"
  shows "laurent_adjoin G \<subseteq> A"
proof
  fix T assume "T \<in> laurent_adjoin G"
  then show "T \<in> A"
    by (induction rule: laurent_adjoin.induct)
       (use assms in \<open>unfold laurent_subalgebra_def; blast\<close>)+
qed

lemma laurent_adjoin_zero [simp]: "0 \<in> laurent_adjoin G"
  using laurent_adjoin.scalar[of 0 G] by (simp add: laurent_scalar_zero)

lemma laurent_adjoin_id [simp]: "id \<in> laurent_adjoin G"
  using laurent_adjoin.scalar[of 1 G] by (simp add: laurent_scalar_one)

lemma laurent_adjoin_smult:
  assumes "T \<in> laurent_adjoin G"
  shows "(\<lambda>f. laurent_smult c (T f)) \<in> laurent_adjoin G"
  using laurent_adjoin.comp[OF laurent_adjoin.scalar assms, of c]
  by (simp add: laurent_comp_def laurent_scalar_def)

definition ramified_operator_algebra :: "nat \<Rightarrow> laurent_operator set" where
  "ramified_operator_algebra l =
    laurent_adjoin (range ramified_coeff_mul \<union> {ramified_derivative l})"

lemma ramified_operator_algebra_linear:
  "T \<in> ramified_operator_algebra l \<Longrightarrow> laurent_linear T"
  unfolding ramified_operator_algebra_def
  by (rule laurent_adjoin_linear)
     (auto intro: ramified_coeff_mul_linear ramified_derivative_linear)

lemma ramified_operator_algebra_subalgebra:
  "laurent_subalgebra (ramified_operator_algebra l)"
  unfolding ramified_operator_algebra_def
  by (rule laurent_adjoin_subalgebra)
     (auto intro: ramified_coeff_mul_linear ramified_derivative_linear)

lemma ramified_operator_algebra_least:
  assumes "laurent_subalgebra A"
    and "\<And>f. ramified_coeff_mul f \<in> A"
    and "ramified_derivative l \<in> A"
  shows "ramified_operator_algebra l \<subseteq> A"
  unfolding ramified_operator_algebra_def
  by (rule laurent_adjoin_least) (use assms in auto)

lemma coeff_mem_ramified_operator_algebra:
  "ramified_coeff_mul f \<in> ramified_operator_algebra l"
  by (auto simp: ramified_operator_algebra_def intro: laurent_adjoin.generator)

lemma derivative_mem_ramified_operator_algebra:
  "ramified_derivative l \<in> ramified_operator_algebra l"
  by (auto simp: ramified_operator_algebra_def intro: laurent_adjoin.generator)

lemma ramified_normal_order:
  "laurent_comp (ramified_derivative l) (ramified_coeff_mul f) =
    laurent_comp (ramified_coeff_mul f) (ramified_derivative l) +
      ramified_coeff_mul (ramified_derivative l f)"
  by (rule ext)
     (simp add: laurent_comp_def ramified_coeff_mul_def ramified_derivative_mul add.commute)

lemma ramified_X_mem:
  "ramified_X l \<in> ramified_operator_algebra l"
proof -
  have "ramified_X l = ramified_coeff_mul (laurent_T (int l))"
    by (rule ext) (simp add: ramified_X_def ramified_coeff_mul_def)
  then show ?thesis using coeff_mem_ramified_operator_algebra by simp
qed

section \<open>Ramified Normal Form\<close>

text \<open>The source RamEnd is exactly the complex-linear carrier in the
existing ambient operator function type. No pointwise operator multiplication
or function-type algebraic power is used for composition or iteration.\<close>

abbreviation ram_end :: "laurent_operator set" where
  "ram_end \<equiv> {T. laurent_linear T}"

lemma ram_end_carrier: "T \<in> ram_end \<longleftrightarrow> laurent_linear T"
  by simp

definition normal_smult :: "complex \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "normal_smult c T = (\<lambda>f. laurent_smult c (T f))"

lemma normal_smult_zero [simp]: "normal_smult 0 T = 0" "normal_smult c 0 = 0"
  by (rule ext; simp add: normal_smult_def laurent_smult_as_multiplication)+

lemma normal_smult_one [simp]: "normal_smult 1 T = T"
  by (rule ext) (simp add: normal_smult_def laurent_smult_as_multiplication)

lemma normal_smult_add_scalar:
  "normal_smult (a + b) T = normal_smult a T + normal_smult b T"
  by (rule ext)
     (simp add: normal_smult_def laurent_smult_as_multiplication
       Poly_Mapping.single_add algebra_simps)

lemma normal_smult_add:
  "normal_smult c (T + U) = normal_smult c T + normal_smult c U"
  by (rule ext) (simp add: normal_smult_def laurent_smult_add)

lemma normal_smult_assoc:
  "normal_smult c (normal_smult d T) = normal_smult (c * d) T"
  by (rule ext)
     (simp add: normal_smult_def laurent_smult_as_multiplication
       mult.assoc[symmetric] Poly_Mapping.mult_single)

lemma normal_smult_minus_one:
  "normal_smult (-1) T = - T"
  by (rule ext)
     (simp add: normal_smult_def laurent_smult_as_multiplication Poly_Mapping.single_uminus)

lemma normal_smult_sum:
  "normal_smult c (\<Sum>p\<in>S. F p) = (\<Sum>p\<in>S. normal_smult c (F p))"
proof (cases "finite S")
  case True
  then show ?thesis
  proof (induction S rule: finite_induct)
    case empty
    show ?case by (simp only: sum.empty normal_smult_zero)
  next
    case (insert x A)
    have sum_F: "(\<Sum>p\<in>insert x A. F p) = F x + (\<Sum>p\<in>A. F p)"
      by (rule sum.insert[OF insert.hyps(1) insert.hyps(2)])
    have sum_scaled:
      "(\<Sum>p\<in>insert x A. normal_smult c (F p)) =
        normal_smult c (F x) + (\<Sum>p\<in>A. normal_smult c (F p))"
      by (rule sum.insert[OF insert.hyps(1) insert.hyps(2)])
    show ?case by (simp only: sum_F sum_scaled normal_smult_add insert.IH)
  qed
next
  case False
  have sum_F: "(\<Sum>p\<in>S. F p) = 0" by (rule sum.infinite[OF False])
  have sum_scaled: "(\<Sum>p\<in>S. normal_smult c (F p)) = 0"
    by (rule sum.infinite[OF False])
  show ?thesis by (simp only: sum_F sum_scaled normal_smult_zero)
qed

lemma normal_smult_linear:
  assumes "laurent_linear T"
  shows "laurent_linear (normal_smult c T)"
proof -
  have "laurent_linear (laurent_comp (laurent_scalar c) T)"
    by (intro laurent_linear_comp laurent_linear_scalar assms)
  then show ?thesis by (simp add: normal_smult_def laurent_comp_def laurent_scalar_def)
qed

lemma laurent_linear_zero: "laurent_linear 0"
  using laurent_linear_scalar[of 0] by (simp add: laurent_scalar_zero)

lemma laurent_linear_zero_apply:
  assumes "laurent_linear T"
  shows "T 0 = 0"
proof -
  have "T (laurent_smult 0 0) = laurent_smult 0 (T 0)"
    using assms unfolding laurent_linear_def by blast
  then show ?thesis by (simp add: laurent_smult_as_multiplication)
qed

lemma laurent_comp_assoc:
  "laurent_comp (laurent_comp T U) V = laurent_comp T (laurent_comp U V)"
  by (simp add: laurent_comp_def)

lemma laurent_comp_id [simp]: "laurent_comp id T = T" "laurent_comp T id = T"
  by (simp_all add: laurent_comp_def)

lemma laurent_comp_zero_left [simp]: "laurent_comp 0 T = 0"
  by (rule ext) (simp add: laurent_comp_def)

lemma laurent_comp_zero_right:
  "laurent_linear T \<Longrightarrow> laurent_comp T 0 = 0"
  by (rule ext) (simp add: laurent_comp_def laurent_linear_zero_apply)

lemma laurent_comp_add_left:
  "laurent_comp (T + U) V = laurent_comp T V + laurent_comp U V"
  by (rule ext) (simp add: laurent_comp_def)

lemma laurent_comp_add_right:
  "laurent_linear T \<Longrightarrow> laurent_comp T (U + V) = laurent_comp T U + laurent_comp T V"
  by (rule ext) (simp add: laurent_comp_def laurent_linear_def)

lemma laurent_comp_smult_left:
  "laurent_comp (normal_smult c T) U = normal_smult c (laurent_comp T U)"
  by (simp add: laurent_comp_def normal_smult_def)

lemma laurent_comp_smult_right:
  "laurent_linear T \<Longrightarrow> laurent_comp T (normal_smult c U) = normal_smult c (laurent_comp T U)"
  by (rule ext) (simp add: laurent_comp_def normal_smult_def laurent_linear_def)

lemma laurent_iterate_linear:
  "laurent_linear T \<Longrightarrow> laurent_linear (T ^^ n)"
proof (induction n)
  case 0
  then show ?case by (simp only: funpow.simps(1) laurent_linear_id)
next
  case (Suc n)
  have "laurent_linear (laurent_comp T (T ^^ n))"
    by (intro laurent_linear_comp Suc)
  then show ?case by (simp add: laurent_comp_def comp_def)
qed

lemma ramified_coeff_mul_mul:
  "laurent_comp (ramified_coeff_mul f) (ramified_coeff_mul g) = ramified_coeff_mul (f * g)"
  by (rule ext) (simp add: laurent_comp_def ramified_coeff_mul_def mult.assoc)

inductive_set laurent_span :: "laurent_operator set \<Rightarrow> laurent_operator set"
  for G where
  generator: "T \<in> G \<Longrightarrow> T \<in> laurent_span G"
| zero: "0 \<in> laurent_span G"
| add: "T \<in> laurent_span G \<Longrightarrow> U \<in> laurent_span G \<Longrightarrow> T + U \<in> laurent_span G"
| smult: "T \<in> laurent_span G \<Longrightarrow> normal_smult c T \<in> laurent_span G"

definition laurent_submodule :: "laurent_operator set \<Rightarrow> bool" where
  "laurent_submodule A \<longleftrightarrow>
    (\<forall>T\<in>A. laurent_linear T) \<and> 0 \<in> A \<and>
    (\<forall>T\<in>A. \<forall>U\<in>A. T + U \<in> A) \<and>
    (\<forall>c T. T \<in> A \<longrightarrow> normal_smult c T \<in> A)"

lemma laurent_span_linear:
  assumes "\<And>T. T \<in> G \<Longrightarrow> laurent_linear T" "T \<in> laurent_span G"
  shows "laurent_linear T"
  using assms(2) by (induction rule: laurent_span.induct)
    (blast intro: assms(1) laurent_linear_zero laurent_linear_add normal_smult_linear)+

lemma laurent_span_submodule:
  "(\<And>T. T \<in> G \<Longrightarrow> laurent_linear T) \<Longrightarrow> laurent_submodule (laurent_span G)"
  by (auto simp: laurent_submodule_def intro: laurent_span_linear laurent_span.intros)

lemma laurent_span_least:
  assumes "G \<subseteq> A" "laurent_submodule A"
  shows "laurent_span G \<subseteq> A"
proof
  fix T assume "T \<in> laurent_span G"
  then show "T \<in> A"
    by (induction rule: laurent_span.induct)
       (use assms in \<open>unfold laurent_submodule_def; blast\<close>)+
qed

lemma laurent_span_diff:
  assumes "T \<in> laurent_span G" "U \<in> laurent_span G"
  shows "T - U \<in> laurent_span G"
proof -
  have "T + normal_smult (-1) U \<in> laurent_span G"
    by (intro laurent_span.add laurent_span.smult assms)
  then show ?thesis by (simp add: normal_smult_minus_one)
qed

definition normal_atom :: "nat \<Rightarrow> (ramified_laurent \<times> nat) \<Rightarrow> laurent_operator" where
  "normal_atom l p = laurent_comp (ramified_coeff_mul (fst p)) (ramified_derivative l ^^ snd p)"

definition normal_span :: "nat \<Rightarrow> laurent_operator set" where
  "normal_span l = laurent_span (range (normal_atom l))"

lemma normal_atom_linear: "laurent_linear (normal_atom l p)"
  unfolding normal_atom_def
  by (intro laurent_linear_comp ramified_coeff_mul_linear laurent_iterate_linear
      ramified_derivative_linear)

lemma normal_span_linear: "T \<in> normal_span l \<Longrightarrow> laurent_linear T"
  unfolding normal_span_def
  by (rule laurent_span_linear) (auto intro: normal_atom_linear)

lemma normal_span_submodule: "laurent_submodule (normal_span l)"
  unfolding normal_span_def
  by (rule laurent_span_submodule) (auto intro: normal_atom_linear)

lemma normal_span_least:
  "range (normal_atom l) \<subseteq> A \<Longrightarrow> laurent_submodule A \<Longrightarrow> normal_span l \<subseteq> A"
  unfolding normal_span_def by (rule laurent_span_least)

lemma normal_atom_mem:
  "laurent_comp (ramified_coeff_mul f) (ramified_derivative l ^^ n) \<in> normal_span l"
  unfolding normal_span_def
  by (rule laurent_span.generator) (auto simp: normal_atom_def intro!: image_eqI[where x="(f,n)"])

lemma normal_span_coeff_left:
  assumes "T \<in> normal_span l"
  shows "laurent_comp (ramified_coeff_mul f) T \<in> normal_span l"
  using assms unfolding normal_span_def
proof (induction rule: laurent_span.induct)
  case (generator T)
  then obtain g n where "T = normal_atom l (g,n)" by auto
  then have "laurent_comp (ramified_coeff_mul f) T = normal_atom l (f * g,n)"
    by (simp add: normal_atom_def laurent_comp_assoc[symmetric] ramified_coeff_mul_mul)
  then show ?case by (auto intro: laurent_span.generator)
next
  case zero
  show ?case
    unfolding laurent_comp_zero_right[OF ramified_coeff_mul_linear]
    by (rule laurent_span.zero)
next
  case (add T U)
  show ?case
    unfolding laurent_comp_add_right[OF ramified_coeff_mul_linear]
    by (rule laurent_span.add[OF add.IH])
next
  case (smult T c)
  show ?case
    unfolding laurent_comp_smult_right[OF ramified_coeff_mul_linear]
    by (rule laurent_span.smult[OF smult.IH])
qed

lemma normal_atom_derivative:
  "laurent_comp (ramified_derivative l) (normal_atom l (f,n)) =
    normal_atom l (f,Suc n) + normal_atom l (ramified_derivative l f,n)"
  by (rule ext)
     (simp add: normal_atom_def laurent_comp_def ramified_coeff_mul_def
       ramified_derivative_mul comp_def add.commute)

lemma normal_span_derivative_left:
  assumes "T \<in> normal_span l"
  shows "laurent_comp (ramified_derivative l) T \<in> normal_span l"
  using assms unfolding normal_span_def
proof (induction rule: laurent_span.induct)
  case (generator T)
  then obtain f n where eq: "T = normal_atom l (f,n)" by auto
  show ?case
    unfolding eq normal_atom_derivative
    by (intro laurent_span.add laurent_span.generator rangeI)
next
  case zero
  show ?case
    unfolding laurent_comp_zero_right[OF ramified_derivative_linear]
    by (rule laurent_span.zero)
next
  case (add T U)
  show ?case
    unfolding laurent_comp_add_right[OF ramified_derivative_linear]
    by (rule laurent_span.add[OF add.IH])
next
  case (smult T c)
  show ?case
    unfolding laurent_comp_smult_right[OF ramified_derivative_linear]
    by (rule laurent_span.smult[OF smult.IH])
qed

lemma normal_span_derivative_pow_left:
  assumes "T \<in> normal_span l"
  shows "laurent_comp (ramified_derivative l ^^ n) T \<in> normal_span l"
proof (induction n)
  case 0
  show ?case using assms by (simp only: funpow.simps(1) laurent_comp_id)
next
  case (Suc n)
  have "laurent_comp (ramified_derivative l) (laurent_comp (ramified_derivative l ^^ n) T) \<in> normal_span l"
    by (rule normal_span_derivative_left[OF Suc])
  then show ?case by (simp add: laurent_comp_def comp_def)
qed

lemma normal_span_mul:
  assumes "T \<in> normal_span l" "U \<in> normal_span l"
  shows "laurent_comp T U \<in> normal_span l"
  using assms(1) unfolding normal_span_def
proof (induction rule: laurent_span.induct)
  case (generator T)
  then obtain f n where eq: "T = normal_atom l (f,n)" by auto
  have "laurent_comp T U \<in> normal_span l"
    unfolding eq normal_atom_def
    by (simp add: laurent_comp_assoc normal_span_coeff_left normal_span_derivative_pow_left
        assms(2))
  then show ?case unfolding normal_span_def .
next
  case zero
  show ?case unfolding laurent_comp_zero_left by (rule laurent_span.zero)
next
  case (add T V)
  show ?case unfolding laurent_comp_add_left by (rule laurent_span.add[OF add.IH])
next
  case (smult T c)
  show ?case unfolding laurent_comp_smult_left by (rule laurent_span.smult[OF smult.IH])
qed

lemma ramified_coeff_mul_one:
  "ramified_coeff_mul 1 = id"
  by (rule ext) (simp add: ramified_coeff_mul_def)

lemma ramified_coeff_mul_C:
  "ramified_coeff_mul (Poly_Mapping.single 0 c) = laurent_scalar c"
  by (rule ext)
     (simp add: ramified_coeff_mul_def laurent_scalar_def laurent_smult_as_multiplication)

lemma normal_span_scalar:
  "laurent_scalar c \<in> normal_span l"
  using normal_atom_mem[where f="Poly_Mapping.single 0 c" and l=l and n=0]
  by (simp only: funpow.simps(1) laurent_comp_id ramified_coeff_mul_C)

lemma normal_span_add:
  "T \<in> normal_span l \<Longrightarrow> U \<in> normal_span l \<Longrightarrow> T + U \<in> normal_span l"
  unfolding normal_span_def by (rule laurent_span.add)

lemma normal_span_diff:
  "T \<in> normal_span l \<Longrightarrow> U \<in> normal_span l \<Longrightarrow> T - U \<in> normal_span l"
  unfolding normal_span_def by (rule laurent_span_diff)

lemma normal_span_subalgebra:
  "laurent_subalgebra (normal_span l)"
  by (auto simp: laurent_subalgebra_def intro: normal_span_linear normal_span_scalar
      normal_span_mul normal_span_add normal_span_diff)

lemma ramified_operator_algebra_normal:
  "T \<in> ramified_operator_algebra l \<Longrightarrow> T \<in> normal_span l"
proof -
  assume member: "T \<in> ramified_operator_algebra l"
  have coeff: "ramified_coeff_mul f \<in> normal_span l" for f
    using normal_atom_mem[where f=f and l=l and n=0]
    by (simp only: funpow.simps(1) laurent_comp_id)
  have deriv: "ramified_derivative l \<in> normal_span l"
    using normal_atom_mem[where f=1 and l=l and n="Suc 0"]
    by (simp only: funpow.simps comp_id ramified_coeff_mul_one laurent_comp_id)
  have "ramified_operator_algebra l \<subseteq> normal_span l"
    by (rule ramified_operator_algebra_least[OF normal_span_subalgebra coeff deriv])
  then show ?thesis using member by blast
qed

text \<open>Actual finite support on coefficient/order pairs, not an informal
finite-span predicate. The following evaluation is the exact Finsupp sum.\<close>

type_synonym normal_coefficients = "(ramified_laurent \<times> nat, complex) poly_mapping"

definition normal_expansion :: "nat \<Rightarrow> normal_coefficients \<Rightarrow> laurent_operator" where
  "normal_expansion l c = (\<Sum>p\<in>Poly_Mapping.keys c.
     normal_smult (Poly_Mapping.lookup c p) (normal_atom l p))"

lemma normal_expansion_zero [simp]: "normal_expansion l 0 = 0"
  by (simp add: normal_expansion_def)

lemma normal_expansion_single:
  "normal_expansion l (Poly_Mapping.single p a) = normal_smult a (normal_atom l p)"
  by (cases "a = 0") (simp_all add: normal_expansion_def)

lemma normal_expansion_add:
  "normal_expansion l (c + d) = normal_expansion l c + normal_expansion l d"
  unfolding normal_expansion_def
  by (rule Poly_Mapping.setsum_keys_plus_distrib)
     (simp_all only: normal_smult_zero normal_smult_add_scalar)

lemma normal_coefficients_scale_lookup:
  "Poly_Mapping.lookup (Poly_Mapping.map ((*) a) c) p = a * Poly_Mapping.lookup c p"
  for c :: normal_coefficients
  by (simp add: Poly_Mapping.map.rep_eq when_def)

lemma normal_expansion_scale:
  "normal_expansion l (Poly_Mapping.map ((*) a) c) = normal_smult a (normal_expansion l c)"
proof -
  have sum_eq:
    "(\<Sum>p\<in>Poly_Mapping.keys (Poly_Mapping.map ((*) a) c).
        normal_smult (Poly_Mapping.lookup (Poly_Mapping.map ((*) a) c) p) (normal_atom l p)) =
      (\<Sum>p\<in>Poly_Mapping.keys c.
        normal_smult (a * Poly_Mapping.lookup c p) (normal_atom l p))"
    by (rule sum.mono_neutral_cong_left)
       (auto simp: Poly_Mapping.in_keys_iff normal_coefficients_scale_lookup)
  show ?thesis
    unfolding normal_expansion_def
    by (simp only: sum_eq normal_smult_sum normal_smult_assoc)
qed

lemma normal_span_finite_expansion:
  assumes "T \<in> normal_span l"
  shows "\<exists>c :: normal_coefficients. normal_expansion l c = T"
  using assms unfolding normal_span_def
proof (induction rule: laurent_span.induct)
  case (generator T)
  then obtain p where "T = normal_atom l p" by auto
  then show ?case using normal_expansion_single[of l p 1] by auto
next
  case zero
  show ?case using normal_expansion_zero[of l] by blast
next
  case (add T U)
  then obtain c d where "normal_expansion l c = T" "normal_expansion l d = U" by blast
  then show ?case using normal_expansion_add[of l c d] by blast
next
  case (smult T a)
  then obtain c where "normal_expansion l c = T" by blast
  then show ?case using normal_expansion_scale[of l a c] by blast
qed

lemma ramified_operator_algebra_finite_normal:
  assumes "T \<in> ramified_operator_algebra l"
  shows "\<exists>c :: normal_coefficients.
    (\<Sum>p\<in>Poly_Mapping.keys c.
      normal_smult (Poly_Mapping.lookup c p)
        (laurent_comp (ramified_coeff_mul (fst p)) (ramified_derivative l ^^ snd p))) = T"
  using normal_span_finite_expansion[OF ramified_operator_algebra_normal[OF assms]]
  by (simp add: normal_expansion_def normal_atom_def)

lemma laurent_adjoin_iterate:
  "T \<in> laurent_adjoin G \<Longrightarrow> (T ^^ n) \<in> laurent_adjoin G"
proof (induction n)
  case 0
  then show ?case by (simp only: funpow.simps(1) laurent_adjoin_id)
next
  case (Suc n)
  have "laurent_comp T (T ^^ n) \<in> laurent_adjoin G"
    by (intro laurent_adjoin.comp Suc)
  then show ?case by (simp add: laurent_comp_def comp_def)
qed

lemma ramified_operator_algebra_submodule:
  "laurent_submodule (ramified_operator_algebra l)"
  unfolding laurent_submodule_def
  using ramified_operator_algebra_linear
  by (auto simp: ramified_operator_algebra_def normal_smult_def
      intro: laurent_adjoin.add laurent_adjoin_smult)

lemma normal_span_le_operator:
  "normal_span l \<subseteq> ramified_operator_algebra l"
proof (rule normal_span_least[OF _ ramified_operator_algebra_submodule])
  show "range (normal_atom l) \<subseteq> ramified_operator_algebra l"
    unfolding normal_atom_def ramified_operator_algebra_def
    by (auto intro: laurent_adjoin.comp laurent_adjoin_iterate laurent_adjoin.generator)
qed

lemma ramified_operator_algebra_eq_normal_span:
  "ramified_operator_algebra l = normal_span l"
  using ramified_operator_algebra_normal normal_span_le_operator by blast

section \<open>Ramified PBW Coefficients\<close>

text \<open>R1A uses finite sequences indexed by derivative order, with actual
complex Laurent polynomial coefficients and arbitrary integer exponents.
This is not the pair-indexed witness carrier of the normal-span parent.
Operator multiplication is explicit composition and operator powers are
function iteration. The evaluation always belongs to the exact complex-linear
endomorphism carrier, with no restriction on the input sequence or parameter.\<close>

type_synonym ramified_pbw_coefficients = "(nat, ramified_laurent) poly_mapping"

text \<open>This first source root reuses the already accepted exact proof.\<close>
lemma ramified_derivative_X:
  "0 < l \<Longrightarrow> ramified_derivative l (laurent_T (int l)) = 1"
  by (rule ramified_derivative_X_unit)

lemma ramified_derivative_one [simp]:
  "ramified_derivative l 1 = 0"
  using ramified_derivative_single_coefficient[of l 0 1] by simp

lemma ramified_derivative_X_pow:
  assumes "0 < l"
  shows "ramified_derivative l (laurent_T (int l) ^ k) =
    laurent_smult (of_nat k) (laurent_T (int l) ^ (k - 1))"
proof (induction k)
  case 0
  show ?case by (simp add: laurent_smult_as_multiplication)
next
  case (Suc k)
  then show ?case
    by (cases k)
       (simp_all add: power_Suc ramified_derivative_mul
         ramified_derivative_X[OF assms] laurent_smult_as_multiplication
         of_nat_Suc Poly_Mapping.single_add algebra_simps)
qed

lemma ramified_iterate_smult:
  "(ramified_derivative l ^^ n) (laurent_smult c f) =
    laurent_smult c ((ramified_derivative l ^^ n) f)"
  using laurent_iterate_linear[OF ramified_derivative_linear, of n]
  unfolding laurent_linear_def by blast

lemma ramified_iterate_zero [simp]:
  "(ramified_derivative l ^^ n) 0 = 0"
  by (rule laurent_linear_zero_apply)
     (intro laurent_iterate_linear ramified_derivative_linear)

lemma ramified_derivative_pow_X_pow_diag:
  assumes "0 < l"
  shows "(ramified_derivative l ^^ k) (laurent_T (int l) ^ k) =
    laurent_smult (of_nat (fact k :: nat)) 1"
proof (induction k)
  case 0
  show ?case by (simp add: laurent_smult_as_multiplication)
next
  case (Suc k)
  have "(ramified_derivative l ^^ Suc k) (laurent_T (int l) ^ Suc k) =
    laurent_smult (of_nat (Suc k))
      ((ramified_derivative l ^^ k) (laurent_T (int l) ^ k))"
    by (simp only: funpow_Suc_right comp_apply ramified_derivative_X_pow[OF assms]
        diff_Suc_1 ramified_iterate_smult)
  also have "\<dots> = laurent_smult (of_nat (fact (Suc k) :: nat)) 1"
    by (simp add: Suc.IH laurent_smult_as_multiplication
        mult.assoc[symmetric] Poly_Mapping.mult_single algebra_simps)
  finally show ?case .
qed

lemma ramified_derivative_pow_X_pow_zero:
  assumes "0 < l" "k < j"
  shows "(ramified_derivative l ^^ j) (laurent_T (int l) ^ k) = 0"
  using assms(2)
proof (induction k arbitrary: j)
  case 0
  then obtain r where "j = Suc r" by (cases j) auto
  then show ?case
    by (simp only: funpow_Suc_right comp_apply power_0 ramified_derivative_one
        ramified_iterate_zero)
next
  case (Suc k)
  then obtain r where r: "j = Suc r" "k < r" by (cases j) auto
  show ?case
    unfolding r(1)
    by (simp only: funpow_Suc_right comp_apply ramified_derivative_X_pow[OF assms(1)]
        diff_Suc_1 ramified_iterate_smult Suc.IH[OF r(2)])
       (simp add: laurent_smult_as_multiplication)
qed

definition ramified_normal_eval ::
  "nat \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> laurent_operator" where
  "ramified_normal_eval l a = (\<Sum>j\<in>Poly_Mapping.keys a.
    laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j))
      (ramified_derivative l ^^ j))"

lemma ramified_normal_eval_apply:
  "ramified_normal_eval l a g = (\<Sum>j\<in>Poly_Mapping.keys a.
    Poly_Mapping.lookup a j * (ramified_derivative l ^^ j) g)"
proof -
  have eval_sum:
    "(\<Sum>j\<in>S. laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j))
       (ramified_derivative l ^^ j)) g =
     (\<Sum>j\<in>S. Poly_Mapping.lookup a j * (ramified_derivative l ^^ j) g)"
    if "finite S" for S
    using that by (induction S rule: finite_induct)
      (simp_all add: laurent_comp_def ramified_coeff_mul_def)
  show ?thesis unfolding ramified_normal_eval_def by (rule eval_sum) simp
qed

lemma laurent_linear_finite_sum:
  assumes "finite S" "\<And>j. j \<in> S \<Longrightarrow> laurent_linear (F j)"
  shows "laurent_linear (\<Sum>j\<in>S. F j)"
  using assms by (induction S rule: finite_induct)
    (auto intro: laurent_linear_zero laurent_linear_add)

lemma ramified_normal_eval_linear:
  "laurent_linear (ramified_normal_eval l a)"
  unfolding ramified_normal_eval_def
  by (intro laurent_linear_finite_sum Poly_Mapping.finite_keys
      laurent_linear_comp ramified_coeff_mul_linear
      laurent_iterate_linear ramified_derivative_linear)

lemma ramified_normal_eval_zero [simp]: "ramified_normal_eval l 0 = 0"
  by (simp add: ramified_normal_eval_def)

lemma ramified_normal_eval_single:
  "ramified_normal_eval l (Poly_Mapping.single n f) =
    laurent_comp (ramified_coeff_mul f) (ramified_derivative l ^^ n)"
  by (cases "f = 0")
     (simp_all add: ramified_normal_eval_def ramified_coeff_mul_def laurent_comp_def fun_eq_iff)

lemma ramified_normal_eval_zero_coeff:
  assumes "0 < l" "ramified_normal_eval l a = 0"
  shows "Poly_Mapping.lookup a k = 0"
proof (induction k rule: less_induct)
  case (less k)
  have sum_zero:
    "(\<Sum>j\<in>Poly_Mapping.keys a. Poly_Mapping.lookup a j *
      (ramified_derivative l ^^ j) (laurent_T (int l) ^ k)) = 0"
    using fun_cong[OF assms(2), of "laurent_T (int l) ^ k"]
    by (simp add: ramified_normal_eval_apply)
  have off_diagonal:
    "Poly_Mapping.lookup a j *
      (ramified_derivative l ^^ j) (laurent_T (int l) ^ k) = 0" if "j \<noteq> k" for j
  proof -
    from that consider "j < k" | "k < j" by arith
    then show ?thesis
      by cases (simp_all add: less.IH ramified_derivative_pow_X_pow_zero[OF assms(1)])
  qed
  have sum_single:
    "(\<Sum>j\<in>Poly_Mapping.keys a. Poly_Mapping.lookup a j *
      (ramified_derivative l ^^ j) (laurent_T (int l) ^ k)) =
      Poly_Mapping.lookup a k * (ramified_derivative l ^^ k) (laurent_T (int l) ^ k)"
  proof -
    have "(\<Sum>j\<in>Poly_Mapping.keys a. Poly_Mapping.lookup a j *
      (ramified_derivative l ^^ j) (laurent_T (int l) ^ k)) =
      (\<Sum>j\<in>{k}. Poly_Mapping.lookup a j *
        (ramified_derivative l ^^ j) (laurent_T (int l) ^ k))"
      by (rule sum.mono_neutral_cong)
         (auto simp: Poly_Mapping.in_keys_iff off_diagonal)
    then show ?thesis by simp
  qed
  have product_zero:
    "Poly_Mapping.lookup a k * laurent_smult (of_nat (fact k :: nat)) 1 = 0"
    using sum_zero sum_single ramified_derivative_pow_X_pow_diag[OF assms(1), of k]
    by simp
  have scalar_nonzero:
    "(Poly_Mapping.single 0 (of_nat (fact k :: nat)) :: ramified_laurent) \<noteq> 0"
  proof
    assume z: "(Poly_Mapping.single 0 (of_nat (fact k :: nat)) :: ramified_laurent) = 0"
    have "Poly_Mapping.lookup (Poly_Mapping.single 0 (of_nat (fact k :: nat))
        :: ramified_laurent) 0 = 0"
      using z by simp
    then show False by simp
  qed
  show ?case using product_zero scalar_nonzero
    by (simp add: laurent_smult_as_multiplication)
qed

lemma ramified_coeff_mul_sub:
  "ramified_coeff_mul (f - g) = ramified_coeff_mul f - ramified_coeff_mul g"
  by (rule ext) (simp add: ramified_coeff_mul_def algebra_simps)

lemma ramified_normal_eval_add:
  "ramified_normal_eval l (a + b) = ramified_normal_eval l a + ramified_normal_eval l b"
  unfolding ramified_normal_eval_def
  by (rule Poly_Mapping.setsum_keys_plus_distrib)
     (simp_all add: ramified_coeff_mul_def laurent_comp_def fun_eq_iff algebra_simps)

lemma ramified_normal_eval_sub:
  "ramified_normal_eval l (a - b) = ramified_normal_eval l a - ramified_normal_eval l b"
proof -
  have "ramified_normal_eval l (a - b) + ramified_normal_eval l b = ramified_normal_eval l a"
    using ramified_normal_eval_add[of l "a - b" b] by simp
  then show ?thesis by (simp add: eq_diff_eq)
qed

lemma ramified_normal_eval_injective:
  assumes "0 < l"
  shows "inj (ramified_normal_eval l)"
proof (rule injI)
  fix a b assume eq: "ramified_normal_eval l a = ramified_normal_eval l b"
  have z: "ramified_normal_eval l (a - b) = 0"
    by (simp add: ramified_normal_eval_sub eq)
  show "a = b"
  proof (rule poly_mapping_eqI)
    fix k
    have "Poly_Mapping.lookup (a - b) k = 0"
      by (rule ramified_normal_eval_zero_coeff[OF assms z])
    then show "Poly_Mapping.lookup a k = Poly_Mapping.lookup b k"
      by (simp add: Poly_Mapping.lookup_minus)
  qed
qed

end
