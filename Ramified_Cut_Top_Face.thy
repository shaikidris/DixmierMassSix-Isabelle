theory Ramified_Cut_Top_Face
  imports Ramified_PBW_Shear
begin

text \<open>Ramified cut setup, coefficient recurrences, weight support, edge coefficients,
face polynomials, and shear top-face structure.\<close>

section \<open>Ramified Cut Setup\<close>

lemma ramified_hom_add:
  "ramified_alg_hom_on l F \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   U \<in> ramified_operator_algebra l \<Longrightarrow> F (T+U) = F T + F U"
  unfolding ramified_alg_hom_on_def by blast
lemma ramified_hom_diff:
  "ramified_alg_hom_on l F \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   U \<in> ramified_operator_algebra l \<Longrightarrow> F (T-U) = F T - F U"
  unfolding ramified_alg_hom_on_def by blast
lemma ramified_hom_comp:
  "ramified_alg_hom_on l F \<Longrightarrow> T \<in> ramified_operator_algebra l \<Longrightarrow>
   U \<in> ramified_operator_algebra l \<Longrightarrow> F (laurent_comp T U) = laurent_comp (F T) (F U)"
  unfolding ramified_alg_hom_on_def by blast
lemma ramified_hom_scalar:
  "ramified_alg_hom_on l F \<Longrightarrow> F (laurent_scalar c) = laurent_scalar c"
  unfolding ramified_alg_hom_on_def by blast
definition ramified_cut_exponent :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "ramified_cut_exponent l rho sigma = (int l div rho) * sigma"
lemma ramified_cut_exponent_weight:
  "rho dvd int l \<Longrightarrow> rho * ramified_cut_exponent l rho sigma = int l * sigma"
  by (simp add: ramified_cut_exponent_def mult.assoc[symmetric] dvd_mult_div_cancel)
definition ramified_cut_shift :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex \<Rightarrow> ramified_laurent" where
  "ramified_cut_shift l rho sigma c = Poly_Mapping.single (ramified_cut_exponent l rho sigma) c"
lemma ramified_cut_shift_scalar_monomial:
  "ramified_cut_shift l rho sigma c =
    laurent_smult c (Poly_Mapping.single (ramified_cut_exponent l rho sigma) 1)"
  by (simp add: ramified_cut_shift_def laurent_smult_def)
definition ramified_cut_aut ::
  "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "ramified_cut_aut l rho sigma c = ramified_shear_hom l (ramified_cut_shift l rho sigma c)"
lemma ramified_cut_aut_certificate:
  "0 < l \<Longrightarrow> ramified_alg_aut_on l (ramified_cut_aut l rho sigma c)
    (ramified_shear_hom l (-ramified_cut_shift l rho sigma c))"
  using ramified_shear_aut_carrier
  by (simp add: ramified_cut_aut_def ramified_shear_aut_def)
lemma ramified_cut_aut_coeff:
  "0 < l \<Longrightarrow> ramified_cut_aut l rho sigma c (ramified_coeff_gen l f) = ramified_coeff_gen l f"
  by (simp add: ramified_cut_aut_def ramified_shear_hom_def ramified_shear_candidate_coeff_gen)
lemma ramified_cut_aut_Y:
  "0 < l \<Longrightarrow> ramified_cut_aut l rho sigma c (ramified_Y_gen l) =
    ramified_Y_gen l + ramified_coeff_gen l (ramified_cut_shift l rho sigma c)"
  by (simp add: ramified_cut_aut_def ramified_shear_hom_def
      ramified_shear_candidate_Y_gen_sub ramified_shifted_Y_gen_eq_add)
lemma ramified_cut_aut_exact_pair:
  assumes "0 < l" "P \<in> ramified_operator_algebra l" "Q \<in> ramified_operator_algebra l"
    "laurent_comp Q P - laurent_comp P Q = id"
  shows "laurent_comp (ramified_cut_aut l rho sigma c Q) (ramified_cut_aut l rho sigma c P) -
    laurent_comp (ramified_cut_aut l rho sigma c P) (ramified_cut_aut l rho sigma c Q) = id"
proof -
  have H: "ramified_alg_hom_on l (ramified_cut_aut l rho sigma c)"
    by (simp add: ramified_cut_aut_def ramified_shear_hom_carrier assms(1))
  have "ramified_cut_aut l rho sigma c (laurent_comp Q P - laurent_comp P Q) =
    laurent_comp (ramified_cut_aut l rho sigma c Q) (ramified_cut_aut l rho sigma c P) -
    laurent_comp (ramified_cut_aut l rho sigma c P) (ramified_cut_aut l rho sigma c Q)"
    by (simp only: ramified_hom_diff[OF H ramified_algebra_comp[OF assms(3,2)]
        ramified_algebra_comp[OF assms(2,3)]]
        ramified_hom_comp[OF H assms(3,2)] ramified_hom_comp[OF H assms(2,3)])
  then show ?thesis
    by (simp add: assms(4) ramified_cut_aut_def ramified_shear_hom_def
        ramified_shear_candidate_one assms(1))
qed
lemma ramified_hom_adjoin_image:
  assumes hom: "ramified_alg_hom_on l F" and generators: "G \<subseteq> ramified_operator_algebra l"
    and member: "T \<in> laurent_adjoin G"
  shows "F T \<in> laurent_adjoin (image F G)"
proof -
  from member have "T \<in> ramified_operator_algebra l \<and> F T \<in> laurent_adjoin (image F G)"
    by (induction rule: laurent_adjoin.induct)
       (use generators in \<open>auto simp only: ramified_hom_add[OF hom] ramified_hom_diff[OF hom]
         ramified_hom_comp[OF hom] ramified_hom_scalar[OF hom] ramified_operator_algebra_def
         intro: laurent_adjoin.intros\<close>)
  then show ?thesis by blast
qed
lemma ramified_aut_generates_forward:
  assumes aut: "ramified_alg_aut_on l F H"
    and P: "P \<in> ramified_operator_algebra l" and Q: "Q \<in> ramified_operator_algebra l"
    and generation: "laurent_adjoin {P,Q} = ramified_operator_algebra l"
  shows "laurent_adjoin {F P,F Q} = ramified_operator_algebra l"
proof
  have hom: "ramified_alg_hom_on l F" "ramified_alg_hom_on l H"
    using aut unfolding ramified_alg_aut_on_def by blast+
  show "laurent_adjoin {F P,F Q} \<subseteq> ramified_operator_algebra l"
    by (rule laurent_adjoin_least)
       (use hom(1) P Q in \<open>auto simp only: ramified_alg_hom_on_def
         intro: ramified_operator_algebra_subalgebra\<close>)
  show "ramified_operator_algebra l \<subseteq> laurent_adjoin {F P,F Q}"
  proof
    fix T assume T: "T \<in> ramified_operator_algebra l"
    have HT: "H T \<in> laurent_adjoin {P,Q}"
      using hom(2) T generation unfolding ramified_alg_hom_on_def by blast
    have "F (H T) \<in> laurent_adjoin (image F {P,Q})"
      by (rule ramified_hom_adjoin_image[OF hom(1) _ HT]) (use P Q in auto)
    then show "T \<in> laurent_adjoin {F P,F Q}"
      using aut T unfolding ramified_alg_aut_on_def by simp
  qed
qed
lemma ramified_cut_aut_generates_iff:
  assumes positive: "0 < l" and P: "P \<in> ramified_operator_algebra l"
    and Q: "Q \<in> ramified_operator_algebra l"
  shows "laurent_adjoin {ramified_cut_aut l rho sigma c P, ramified_cut_aut l rho sigma c Q} =
    ramified_operator_algebra l \<longleftrightarrow> laurent_adjoin {P,Q} = ramified_operator_algebra l"
proof -
  let ?F = "ramified_cut_aut l rho sigma c"
  let ?H = "ramified_shear_hom l (-ramified_cut_shift l rho sigma c)"
  have aut: "ramified_alg_aut_on l ?F ?H"
    by (rule ramified_cut_aut_certificate[OF positive])
  have swapped: "ramified_alg_aut_on l ?H ?F"
    using aut unfolding ramified_alg_aut_on_def by blast
  have FP: "?F P \<in> ramified_operator_algebra l" and FQ: "?F Q \<in> ramified_operator_algebra l"
    using aut P Q unfolding ramified_alg_aut_on_def ramified_alg_hom_on_def by blast+
  have inverse: "?H (?F P) = P" "?H (?F Q) = Q"
    using aut P Q unfolding ramified_alg_aut_on_def by blast+
  show ?thesis
    using ramified_aut_generates_forward[OF aut P Q]
      ramified_aut_generates_forward[OF swapped FP FQ]
    by (simp add: inverse) blast
qed

section \<open>Ramified Cut Recurrence\<close>

definition ramified_shift_pbw_step ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> (nat,ramified_laurent) poly_mapping \<Rightarrow>
    (nat,ramified_laurent) poly_mapping" where
  "ramified_shift_pbw_step l h a = ramified_derivative_left_linear l a + ramified_coeff_left_linear h a"
lemma ramified_normal_eval_shift_step:
  "ramified_normal_eval l (ramified_shift_pbw_step l h a) =
    laurent_comp (ramified_shifted_Y l h) (ramified_normal_eval l a)"
  by (simp add: ramified_shift_pbw_step_def ramified_normal_eval_add
      ramified_normal_eval_derivative_left ramified_normal_eval_coeff_left
      ramified_shifted_Y_def laurent_comp_add_left)
primrec ramified_shift_pbw_power ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> nat \<Rightarrow> (nat,ramified_laurent) poly_mapping" where
  "ramified_shift_pbw_power l h 0 = Poly_Mapping.single 0 1"
| "ramified_shift_pbw_power l h (Suc n) = ramified_shift_pbw_step l h (ramified_shift_pbw_power l h n)"
lemma ramified_shift_pbw_power_eval:
  "ramified_normal_eval l (ramified_shift_pbw_power l h n) = (ramified_shifted_Y l h ^^ n)"
proof (induction n)
  case 0
  show ?case by (simp only: ramified_shift_pbw_power.simps ramified_normal_eval_single
      ramified_coeff_mul_one funpow.simps(1) laurent_comp_id)
next
  case (Suc n)
  have step: "laurent_comp (ramified_shifted_Y l h) (ramified_shifted_Y l h ^^ n) =
    (ramified_shifted_Y l h ^^ Suc n)"
    using laurent_comp_funpow_Suc[of "ramified_shifted_Y l h" n] by simp
  show ?case
    by (simp only: ramified_shift_pbw_power.simps ramified_normal_eval_shift_step Suc.IH step)
qed
lemma ramified_shift_pbw_power_carrier:
  "(ramified_shifted_Y_gen l h ^^ n) \<in> ramified_operator_algebra l"
proof (induction n)
  case 0
  show ?case by (simp only: funpow.simps(1))
      (simp only: ramified_operator_algebra_def laurent_adjoin_id)
next
  case (Suc n)
  have "laurent_comp (ramified_shifted_Y_gen l h) (ramified_shifted_Y_gen l h ^^ n)
      \<in> ramified_operator_algebra l"
    by (rule ramified_algebra_comp[OF ramified_shifted_Y_gen_carrier Suc.IH])
  then show ?case by (simp only: funpow.simps laurent_comp_def comp_def)
qed
lemma ramified_shift_pbw_power_canonical:
  "0 < l \<Longrightarrow> ramified_pbw_coeffs l (ramified_shifted_Y_gen l h ^^ n) =
    ramified_shift_pbw_power l h n"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (assumption, rule ramified_shift_pbw_power_carrier,
       simp only: ramified_shift_pbw_power_eval ramified_shifted_Y_gen_def)

section \<open>Ramified Cut Coeff Recurrence\<close>

lemma ramified_coeff_left_linear_apply:
  "Poly_Mapping.lookup (ramified_coeff_left_linear h a) j = h * Poly_Mapping.lookup a j"
  unfolding ramified_coeff_left_linear_def
  by (cases "j \<in> Poly_Mapping.keys a")
     (simp_all add: Poly_Mapping.lookup_sum Poly_Mapping.lookup_single when_def
         Poly_Mapping.in_keys_iff)

lemma ramified_derivative_left_linear_apply:
  "Poly_Mapping.lookup (ramified_derivative_left_linear l a) j =
    (if j = 0 then 0 else Poly_Mapping.lookup a (j-1)) +
      ramified_derivative l (Poly_Mapping.lookup a j)"
proof -
  have index: "\<And>k. Suc k = j \<longleftrightarrow> j \<noteq> 0 \<and> k = j-1" by presburger
  show ?thesis
    unfolding ramified_derivative_left_linear_def
    by (cases "j = 0"; cases "j \<in> Poly_Mapping.keys a"; cases "j-1 \<in> Poly_Mapping.keys a")
       (simp_all add: Poly_Mapping.lookup_sum Poly_Mapping.lookup_add Poly_Mapping.lookup_single
         sum.distrib index when_def Poly_Mapping.in_keys_iff
         laurent_linear_zero_apply[OF ramified_derivative_linear])
qed
lemma ramified_shift_pbw_step_apply:
  "Poly_Mapping.lookup (ramified_shift_pbw_step l h a) j =
    (if j=0 then 0 else Poly_Mapping.lookup a (j-1)) +
      ramified_derivative l (Poly_Mapping.lookup a j) + h * Poly_Mapping.lookup a j"
  by (simp add: ramified_shift_pbw_step_def Poly_Mapping.lookup_add
      ramified_derivative_left_linear_apply ramified_coeff_left_linear_apply)
lemma ramified_shift_pbw_power_zero_above:
  "n < j \<Longrightarrow> Poly_Mapping.lookup (ramified_shift_pbw_power l h n) j = 0"
proof (induction n arbitrary: j)
  case 0
  then have "j \<noteq> 0" by presburger
  then show ?case by (simp only: ramified_shift_pbw_power.simps Poly_Mapping.lookup_single when_def)
      simp
next
  case (Suc n)
  have "j \<noteq> 0" "n < j-1" "n < j" using Suc.prems by presburger+
  then show ?case
    by (simp add: ramified_shift_pbw_step_apply Suc.IH
        laurent_linear_zero_apply[OF ramified_derivative_linear])
qed
lemma ramified_shift_pbw_power_top:
  "Poly_Mapping.lookup (ramified_shift_pbw_power l h n) n = 1"
  by (induction n)
     (simp_all add: ramified_shift_pbw_step_apply ramified_shift_pbw_power_zero_above
       laurent_linear_zero_apply[OF ramified_derivative_linear])
lemma ramified_shifted_Y_gen_order:
  assumes positive: "0 < l"
  shows "ramified_pbw_order l (ramified_shifted_Y_gen l h ^^ n) = n"
proof -
  let ?S = "insert 0 (Poly_Mapping.keys (ramified_shift_pbw_power l h n))"
  have bound: "\<And>j. j \<in> ?S \<Longrightarrow> j \<le> n"
    using ramified_shift_pbw_power_zero_above[of n _ l h]
    by (auto simp: Poly_Mapping.in_keys_iff) (meson not_le)
  have member: "n \<in> ?S"
    by (simp add: Poly_Mapping.in_keys_iff ramified_shift_pbw_power_top)
  have "Max ?S = n"
  proof (rule antisym)
    show "Max ?S \<le> n" by (rule Max.boundedI) (auto intro: bound)
    show "n \<le> Max ?S" by (rule Max.coboundedI) (simp, rule member)
  qed
  then show ?thesis
    by (simp add: ramified_pbw_order_def ramified_shift_pbw_power_canonical[OF positive])
qed

section \<open>Ramified Cut Weight Support\<close>

lemmas ramified_derivative_coeff = ramified_derivative_lookup
lemmas ramified_derivative_support_subset = ramified_derivative_support

definition laurent_upper :: "ramified_laurent \<Rightarrow> int \<Rightarrow> bool" where
  "laurent_upper f B \<longleftrightarrow> (\<forall>i\<in>Poly_Mapping.keys f. i \<le> B)"

lemma laurent_upper_derivative:
  "laurent_upper f B \<Longrightarrow> laurent_upper (ramified_derivative l f) (B-int l)"
  using ramified_derivative_support[of l f]
  unfolding laurent_upper_def by force

lemma laurent_upper_add:
  "laurent_upper f B \<Longrightarrow> laurent_upper g B \<Longrightarrow> laurent_upper (f+g) B"
  using Poly_Mapping.keys_add[of f g] unfolding laurent_upper_def by blast

lemma laurent_upper_cut_shift_mul:
  assumes "laurent_upper f B"
  shows "laurent_upper (ramified_cut_shift l rho sigma c * f)
    (B+ramified_cut_exponent l rho sigma)"
proof -
  have shift: "Poly_Mapping.keys (ramified_cut_shift l rho sigma c) \<subseteq>
    {ramified_cut_exponent l rho sigma}"
    by (simp add: ramified_cut_shift_def)
  show ?thesis
    using Poly_Mapping.keys_mult[of "ramified_cut_shift l rho sigma c" f] shift assms
    unfolding laurent_upper_def by force
qed

lemma laurent_upper_zero: "laurent_upper 0 B"
  by (simp add: laurent_upper_def)
lemma laurent_upper_mono:
  "B \<le> C \<Longrightarrow> laurent_upper f B \<Longrightarrow> laurent_upper f C"
  unfolding laurent_upper_def by auto
lemma laurent_upper_one: "laurent_upper 1 0"
  by (simp add: laurent_upper_def)

lemma ramified_cut_exponent_gt_neg_index:
  assumes "0 < l" "0 < rho" "rho dvd int l" "0 < rho+sigma"
  shows "-int l < ramified_cut_exponent l rho sigma"
proof -
  have weight: "rho * ramified_cut_exponent l rho sigma = int l * sigma"
    by (rule ramified_cut_exponent_weight[OF assms(3)])
  have identity: "rho * (ramified_cut_exponent l rho sigma + int l) = int l * (rho+sigma)"
    using weight by (simp add: algebra_simps)
  have product: "0 < rho * (ramified_cut_exponent l rho sigma + int l)"
    by (simp only: identity) (use assms(1,4) in simp)
  have "0 < ramified_cut_exponent l rho sigma + int l"
  proof (rule ccontr)
    assume "\<not> 0 < ramified_cut_exponent l rho sigma + int l"
    then have "rho * (ramified_cut_exponent l rho sigma + int l) \<le> rho*0"
      by (intro mult_left_mono) (use assms(2) in auto)
    then show False using product by simp
  qed
  then show ?thesis by arith
qed

lemma ramified_cut_power_upper:
  assumes positive: "0 < l" and rho: "0 < rho" and divides: "rho dvd int l"
    and sum_positive: "0 < rho+sigma"
  shows "laurent_upper
    (Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j)
    ((int n-int j)*ramified_cut_exponent l rho sigma)"
proof -
  let ?k = "ramified_cut_exponent l rho sigma"
  have hk: "-int l < ?k"
    by (rule ramified_cut_exponent_gt_neg_index[OF positive rho divides sum_positive])
  show ?thesis
  proof (induction n arbitrary: j)
    case 0
    show ?case
    proof (cases "j=0")
      case True
      then show ?thesis
        by (simp only: ramified_shift_pbw_power.simps Poly_Mapping.lookup_single when_def)
        (simp add: laurent_upper_one)
    next
      case False
      then have "0 < j" by simp
      then show ?thesis by (simp add: ramified_shift_pbw_power_zero_above
          Poly_Mapping.lookup_one when_def laurent_upper_zero)
    qed
  next
    case (Suc n)
    let ?a = "ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n"
    let ?B = "(int (Suc n)-int j)*?k"
    have prev: "laurent_upper (if j=0 then 0 else Poly_Mapping.lookup ?a (j-1)) ?B"
    proof (cases "j=0")
      case True then show ?thesis by (simp add: laurent_upper_zero)
    next
      case False
      then have cast: "int (j-1)=int j-1" by presburger
      have eq: "(int n-int (j-1))*?k=?B" by (subst cast) (simp add: algebra_simps)
      show ?thesis using Suc.IH[of "j-1"] False by (simp only: if_False eq)
    qed
    have derivative: "laurent_upper (ramified_derivative l (Poly_Mapping.lookup ?a j)) ?B"
    proof (rule laurent_upper_mono[OF _ laurent_upper_derivative[OF Suc.IH[of j]]])
      show "(int n-int j)*?k-int l \<le> ?B"
        using hk by (simp add: algebra_simps)
    qed
    have shift: "laurent_upper (ramified_cut_shift l rho sigma c * Poly_Mapping.lookup ?a j) ?B"
      using laurent_upper_cut_shift_mul[OF Suc.IH[of j], of l rho sigma c]
      by (simp add: algebra_simps)
    show ?case
      by (simp only: ramified_shift_pbw_power.simps ramified_shift_pbw_step_apply)
         (rule laurent_upper_add[OF laurent_upper_add[OF prev derivative] shift])
  qed
qed

lemma ramified_cut_power_weight_upper:
  assumes positive: "0 < l" and rho: "0 < rho" and divides: "rho dvd int l"
    and sum_positive: "0 < rho+sigma"
    and member: "(i,j) \<in> ramified_pbw_support l
      (ramified_shifted_Y_gen l (ramified_cut_shift l rho sigma c) ^^ n)"
  shows "ramified_weight l rho sigma (i,j) \<le> int n * int l * sigma"
proof -
  have carrier: "(ramified_shifted_Y_gen l (ramified_cut_shift l rho sigma c) ^^ n)
      \<in> ramified_operator_algebra l" by (rule ramified_shift_pbw_power_carrier)
  have nonzero: "Poly_Mapping.lookup
    (Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j) i \<noteq> 0"
    using ramified_pbw_support_mem_iff[OF positive carrier, of i j] member
    by (simp add: ramified_pbw_coeff_def ramified_shift_pbw_power_canonical[OF positive])
  have upper: "i \<le> (int n-int j)*ramified_cut_exponent l rho sigma"
    using ramified_cut_power_upper[OF positive rho divides sum_positive, of c n j] nonzero
    by (simp add: laurent_upper_def Poly_Mapping.in_keys_iff)
  have scaled: "rho*i \<le> rho*((int n-int j)*ramified_cut_exponent l rho sigma)"
    by (rule mult_left_mono[OF upper]) (use rho in simp)
  have edge: "rho*((int n-int j)*ramified_cut_exponent l rho sigma) =
      (int n-int j)*(int l*sigma)"
  proof -
    have "rho*((int n-int j)*ramified_cut_exponent l rho sigma) =
      (int n-int j)*(rho*ramified_cut_exponent l rho sigma)" by (simp add: algebra_simps)
    then show ?thesis by (simp only: ramified_cut_exponent_weight[OF divides])
  qed
  show ?thesis using scaled
    by (simp only: edge ramified_weight_def fst_conv snd_conv) (simp add: algebra_simps; arith)
qed

lemma ramified_cut_power_top_support:
  "0 < l \<Longrightarrow> (0,n) \<in> ramified_pbw_support l
    (ramified_shifted_Y_gen l (ramified_cut_shift l rho sigma c) ^^ n)"
  by (subst ramified_pbw_support_mem_iff)
     (simp_all add: ramified_shift_pbw_power_carrier ramified_pbw_coeff_def
       ramified_shift_pbw_power_canonical ramified_shift_pbw_power_top)

lemma ramified_cut_power_weight_deg:
  assumes "0 < l" "0 < rho" "rho dvd int l" "0 < rho+sigma"
  shows "ramified_weight_deg l rho sigma
    (ramified_shifted_Y_gen l (ramified_cut_shift l rho sigma c) ^^ n) = int n*int l*sigma"
proof -
  let ?T = "ramified_shifted_Y_gen l (ramified_cut_shift l rho sigma c) ^^ n"
  let ?S = "image (ramified_weight l rho sigma) (ramified_pbw_support l ?T)"
  have finite: "finite ?S" by (simp add: ramified_pbw_support_finite)
  have top: "(0,n) \<in> ramified_pbw_support l ?T"
    by (rule ramified_cut_power_top_support[OF assms(1)])
  have attained: "int n*int l*sigma \<in> ?S"
    using top by (force simp: ramified_weight_def algebra_simps)
  have nonempty: "?S \<noteq> {}" using attained by blast
  have bound: "\<And>w. w \<in> ?S \<Longrightarrow> w \<le> int n*int l*sigma"
    using ramified_cut_power_weight_upper[OF assms] by auto
  have "Max ?S = int n*int l*sigma"
  proof (rule antisym)
    show "Max ?S \<le> int n*int l*sigma" by (rule Max.boundedI[OF finite nonempty bound])
    show "int n*int l*sigma \<le> Max ?S" by (rule Max.coboundedI[OF finite attained])
  qed
  then show ?thesis using top by (auto simp: ramified_weight_deg_def)
qed

section \<open>Ramified Cut Edge Coeff\<close>

lemma laurent_upper_coeff_zero_above:
  "laurent_upper f B \<Longrightarrow> B<i \<Longrightarrow> Poly_Mapping.lookup f i = 0"
  unfolding laurent_upper_def by (metis Poly_Mapping.in_keys_iff not_le)

lemma ramified_cut_shift_mul_coeff:
  "Poly_Mapping.lookup (ramified_cut_shift l rho sigma c * f) i =
    c * Poly_Mapping.lookup f (i-ramified_cut_exponent l rho sigma)"
proof -
  have index: "\<And>q. i = ramified_cut_exponent l rho sigma + q \<longleftrightarrow>
    q = i-ramified_cut_exponent l rho sigma" by arith
  show ?thesis
    by (simp add: ramified_cut_shift_def Poly_Mapping.lookup_mult Poly_Mapping.lookup_single
      when_mult index)
qed

definition ramified_cut_edge_coeff ::
  "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex" where
  "ramified_cut_edge_coeff l rho sigma c n j =
    Poly_Mapping.lookup
      (Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j)
      ((int n-int j)*ramified_cut_exponent l rho sigma)"

lemma ramified_cut_edge_coeff_succ:
  assumes positive: "0<l" and rho: "0<rho"
    and divides: "rho dvd int l" and sum_positive: "0<rho+sigma"
  shows "ramified_cut_edge_coeff l rho sigma c (Suc n) j =
    (if j=0 then 0 else ramified_cut_edge_coeff l rho sigma c n (j-1)) +
      c * ramified_cut_edge_coeff l rho sigma c n j"
proof -
  let ?k = "ramified_cut_exponent l rho sigma"
  let ?a = "ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n"
  let ?E = "(int (Suc n)-int j)*?k"
  have hk: "-int l < ?k"
    by (rule ramified_cut_exponent_gt_neg_index[OF positive rho divides sum_positive])
  have above: "(int n-int j)*?k < ?E+int l" using hk by (simp add: algebra_simps)
  have derivative: "Poly_Mapping.lookup (ramified_derivative l (Poly_Mapping.lookup ?a j)) ?E = 0"
    using laurent_upper_coeff_zero_above[OF
      ramified_cut_power_upper[OF positive rho divides sum_positive, of c n j] above]
    by (simp add: ramified_derivative_coeff)
  have shift: "Poly_Mapping.lookup (ramified_cut_shift l rho sigma c * Poly_Mapping.lookup ?a j) ?E =
      c * ramified_cut_edge_coeff l rho sigma c n j"
    by (simp add: ramified_cut_shift_mul_coeff ramified_cut_edge_coeff_def algebra_simps)
  have prev: "Poly_Mapping.lookup (if j=0 then 0 else Poly_Mapping.lookup ?a (j-1)) ?E =
    (if j=0 then 0 else ramified_cut_edge_coeff l rho sigma c n (j-1))"
  proof (cases "j=0")
    case True then show ?thesis by simp
  next
    case False
    then have cast: "int (j-1)=int j-1" by presburger
    have index: "?E = (int n-int (j-1))*?k" by (subst cast) (simp add: algebra_simps)
    show ?thesis using False by (simp only: if_False ramified_cut_edge_coeff_def index)
  qed
  show ?thesis
    unfolding ramified_cut_edge_coeff_def
    by (simp only: ramified_shift_pbw_power.simps ramified_shift_pbw_step_apply
        Poly_Mapping.lookup_add derivative prev shift add_0_right ramified_cut_edge_coeff_def)
qed

lemma ramified_cut_edge_coeff_binomial:
  assumes positive: "0<l" and rho: "0<rho"
    and divides: "rho dvd int l" and sum_positive: "0<rho+sigma"
  shows "ramified_cut_edge_coeff l rho sigma c n j = of_nat (n choose j) * c^(n-j)"
proof (induction n arbitrary: j)
  case 0
  show ?case
  proof (cases j)
    case 0 then show ?thesis
      by (simp only: ramified_cut_edge_coeff_def ramified_shift_pbw_power.simps
        Poly_Mapping.lookup_single when_def) simp
  next
    case (Suc m)
    then show ?thesis
      by (simp add: ramified_cut_edge_coeff_def ramified_shift_pbw_power_zero_above
          Poly_Mapping.lookup_one when_def)
  qed
next
  case (Suc n)
  show ?case
  proof (cases j)
    case 0
    then show ?thesis
      by (simp add: ramified_cut_edge_coeff_succ[OF positive rho divides sum_positive] Suc.IH
          power_Suc mult.commute)
  next
    case (Suc m)
    show ?thesis
    proof (cases "Suc m \<le> n")
      case True
      have exponent: "n-m = Suc (n-Suc m)" using True by presburger
      show ?thesis
        by (simp add: Suc ramified_cut_edge_coeff_succ[OF positive rho divides sum_positive]
          Suc.IH exponent power_Suc algebra_simps)
    next
      case False
      show ?thesis
      proof (cases "m=n")
        case True
        then show ?thesis
          by (simp add: Suc ramified_cut_edge_coeff_succ[OF positive rho divides sum_positive]
              Suc.IH)
      next
        case False
        then have above: "Suc n < Suc m" using \<open>\<not>Suc m \<le> n\<close> by presburger
        show ?thesis
          by (simp only: Suc ramified_cut_edge_coeff_def
              ramified_shift_pbw_power_zero_above[OF above] binomial_eq_0[OF above]; simp)
      qed
    qed
  qed
qed

lemma ramified_cut_power_edge_pbw_coeff:
  "0<l \<Longrightarrow> 0<rho \<Longrightarrow> rho dvd int l \<Longrightarrow> 0<rho+sigma \<Longrightarrow>
    ramified_pbw_coeff l
      (ramified_shifted_Y_gen l (ramified_cut_shift l rho sigma c) ^^ n)
      ((int n-int j)*ramified_cut_exponent l rho sigma) j =
    of_nat (n choose j) * c^(n-j)"
  by (simp add: ramified_pbw_coeff_def ramified_shift_pbw_power_canonical
      ramified_cut_edge_coeff_binomial[unfolded ramified_cut_edge_coeff_def])

section \<open>Ramified Face Polynomial\<close>

definition ramified_face_polynomial ::
  "nat \<Rightarrow> laurent_operator \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex poly" where
  "ramified_face_polynomial l T r k =
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      monom (ramified_pbw_coeff l T (r-k*int j) j) j)"

lemma ramified_face_polynomial_coeff:
  "coeff (ramified_face_polynomial l T r k) j = ramified_pbw_coeff l T (r-k*int j) j"
  by (cases "j \<in> Poly_Mapping.keys (ramified_pbw_coeffs l T)")
     (simp_all add: ramified_face_polynomial_def coeff_sum ramified_pbw_coeff_def
         Poly_Mapping.in_keys_iff)

lemma ramified_face_polynomial_ne_zero_of_coeff:
  "ramified_pbw_coeff l T (r-k*int j) j \<noteq> 0 \<Longrightarrow> ramified_face_polynomial l T r k \<noteq> 0"
  by (metis ramified_face_polynomial_coeff coeff_0)

lemma ramified_cut_weight_point_index:
  assumes "0<rho" "rho dvd int l" "ramified_weight l rho sigma (i,j) = rho*r"
  shows "i = r-ramified_cut_exponent l rho sigma*int j"
proof -
  have "rho*(i+ramified_cut_exponent l rho sigma*int j) = ramified_weight l rho sigma (i,j)"
    by (simp only: ramified_weight_def fst_conv snd_conv distrib_left mult.assoc[symmetric]
        ramified_cut_exponent_weight[OF assms(2)])
  then have "i+ramified_cut_exponent l rho sigma*int j=r"
    using assms(1,3) by simp
  then show ?thesis by arith
qed

lemma ramified_face_polynomial_ne_zero_of_weight_point:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l"
    "(i,j)\<in>ramified_pbw_support l T" "ramified_weight l rho sigma (i,j)=rho*r"
  shows "ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma) \<noteq> 0"
  using ramified_pbw_support_mem_iff[OF assms(1,2), of i j] assms(5)
    ramified_cut_weight_point_index[OF assms(3,4,6)]
  by (intro ramified_face_polynomial_ne_zero_of_coeff[where j=j]) simp

lemma polynomial_translate_inverse:
  "pcompose (pcompose p [:c,1:]) [:-c,1:] = (p::complex poly)"
  by (simp only: pcompose_assoc[symmetric]) (simp add: pcompose_pCons algebra_simps)

lemma ramified_face_polynomial_translate_ne_zero:
  "ramified_face_polynomial l T r k \<noteq> 0 \<Longrightarrow>
    pcompose (ramified_face_polynomial l T r k) [:c,1:] \<noteq> 0"
  using polynomial_translate_inverse[of "ramified_face_polynomial l T r k" c]
  by (metis pcompose_0)

lemma ramified_cut_face_translate_ne_zero_of_weight_point:
  "0<l \<Longrightarrow> T\<in>ramified_operator_algebra l \<Longrightarrow> 0<rho \<Longrightarrow> rho dvd int l \<Longrightarrow>
   (i,j)\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma (i,j)=rho*r \<Longrightarrow>
   pcompose (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)) [:c,1:] \<noteq> 0"
  by (intro ramified_face_polynomial_translate_ne_zero
      ramified_face_polynomial_ne_zero_of_weight_point) assumption+

section \<open>Ramified Shear PBW Sum\<close>

definition ramified_shear_pbw_sum ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> ramified_pbw_coefficients \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_shear_pbw_sum l h a =
    (\<Sum>n\<in>Poly_Mapping.keys a.
      ramified_coeff_left_linear (Poly_Mapping.lookup a n) (ramified_shift_pbw_power l h n))"
lemma ramified_shear_pbw_sum_eval:
  "ramified_normal_eval l (ramified_shear_pbw_sum l h a) = ramified_shift_eval l h a"
  by (simp add: ramified_shear_pbw_sum_def ramified_normal_eval_sum
      ramified_normal_eval_coeff_left ramified_shift_pbw_power_eval ramified_shift_eval_def)
lemma ramified_cut_aut_mem:
  "0<l \<Longrightarrow> T\<in>ramified_operator_algebra l \<Longrightarrow>
    ramified_cut_aut l rho sigma c T \<in> ramified_operator_algebra l"
  by (simp add: ramified_cut_aut_def ramified_shear_hom_def ramified_shear_candidate_mem)
lemma ramified_cut_aut_pbw_coeffs_sum:
  "0<l \<Longrightarrow> T\<in>ramified_operator_algebra l \<Longrightarrow>
   ramified_pbw_coeffs l (ramified_cut_aut l rho sigma c T) =
   ramified_shear_pbw_sum l (ramified_cut_shift l rho sigma c) (ramified_pbw_coeffs l T)"
  by (rule ramified_pbw_coeffs_eq_of_eval)
     (simp_all add: ramified_cut_aut_mem ramified_shear_pbw_sum_eval
       ramified_cut_aut_def ramified_shear_hom_def ramified_shear_candidate_def ramified_shift_eval_mem)
lemma ramified_cut_aut_pbw_coeff_finset:
  "0<l \<Longrightarrow> T\<in>ramified_operator_algebra l \<Longrightarrow>
   ramified_pbw_coeff l (ramified_cut_aut l rho sigma c T) i j =
   (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n *
      Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j) i)"
  by (simp add: ramified_pbw_coeff_def ramified_cut_aut_pbw_coeffs_sum
      ramified_shear_pbw_sum_def Poly_Mapping.lookup_sum ramified_coeff_left_linear_apply)

lemma laurent_mult_coeff_finset:
  "Poly_Mapping.lookup (f*g) i =
    (\<Sum>u\<in>Poly_Mapping.keys f. Poly_Mapping.lookup f u * Poly_Mapping.lookup g (i-u))"
  for f g :: ramified_laurent and i :: int
proof -
  have index: "\<And>u q. i=u+q \<longleftrightarrow> q=i-u" by arith
  have "Poly_Mapping.lookup (f*g) i =
    Sum_any (\<lambda>u. Poly_Mapping.lookup f u * Poly_Mapping.lookup g (i-u))"
    by (simp add: Poly_Mapping.lookup_mult index)
  also have "... = (\<Sum>u\<in>Poly_Mapping.keys f. Poly_Mapping.lookup f u * Poly_Mapping.lookup g (i-u))"
    by (rule Sum_any.expand_superset) (auto simp: Poly_Mapping.in_keys_iff)
  finally show ?thesis .
qed
lemma laurent_upper_mul_edge:
  assumes "laurent_upper f B" "laurent_upper g C"
  shows "Poly_Mapping.lookup (f*g) (B+C) = Poly_Mapping.lookup f B * Poly_Mapping.lookup g C"
proof -
  have atom: "Poly_Mapping.lookup f u * Poly_Mapping.lookup g (B+C-u) =
    (if u=B then Poly_Mapping.lookup f B * Poly_Mapping.lookup g C else 0)"
    if "u\<in>Poly_Mapping.keys f" for u
  proof (cases "u=B")
    case True then show ?thesis by simp
  next
    case False
    have "u\<le>B" using assms(1) that unfolding laurent_upper_def by blast
    then have "C<B+C-u" using False by arith
    then show ?thesis using laurent_upper_coeff_zero_above[OF assms(2)] False by simp
  qed
  show ?thesis
    by (simp only: laurent_mult_coeff_finset)
       (simp add: atom Poly_Mapping.in_keys_iff)
qed
lemma laurent_upper_mul:
  "laurent_upper f B \<Longrightarrow> laurent_upper g C \<Longrightarrow> laurent_upper (f*g) (B+C)"
  using Poly_Mapping.keys_mult[of f g] unfolding laurent_upper_def by force
lemma laurent_upper_finset_sum:
  "finite S \<Longrightarrow> (\<And>x. x\<in>S \<Longrightarrow> laurent_upper (f x) B) \<Longrightarrow> laurent_upper (sum f S) B"
  by (induction S rule: finite_induct) (auto intro: laurent_upper_zero laurent_upper_add)
lemma ramified_cut_aut_edge_coeff_finset:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    and upper: "\<And>n. laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n)
      (r-ramified_cut_exponent l rho sigma*int n)"
  shows "ramified_pbw_coeff l (ramified_cut_aut l rho sigma c T)
      (r-ramified_cut_exponent l rho sigma*int j) j =
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      ramified_pbw_coeff l T (r-ramified_cut_exponent l rho sigma*int n) n *
      (of_nat (n choose j) * c^(n-j)))"
proof -
  let ?k = "ramified_cut_exponent l rho sigma"
  have atom: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n *
      Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j)
      (r-?k*int j) =
      ramified_pbw_coeff l T (r-?k*int n) n * (of_nat (n choose j)*c^(n-j))" for n
  proof -
    have index: "r-?k*int j = (r-?k*int n)+(int n-int j)*?k" by (simp add: algebra_simps)
    show ?thesis
      by (simp only: index laurent_upper_mul_edge[OF upper[of n]
        ramified_cut_power_upper[OF assms(1,3,4,5), of c n j]]
        ramified_cut_edge_coeff_binomial[OF assms(1,3,4,5), unfolded ramified_cut_edge_coeff_def]
        ramified_pbw_coeff_def)
  qed
  show ?thesis by (simp only: ramified_cut_aut_pbw_coeff_finset[OF assms(1,2)] atom)
qed

definition polynomial_support :: "complex poly \<Rightarrow> nat set" where
  "polynomial_support p = {n. coeff p n \<noteq> 0}"
lemma polynomial_support_finite: "finite (polynomial_support p)"
  unfolding polynomial_support_def
  by (rule finite_subset[where B="{..degree p}"]) (auto dest: le_degree)
lemma polynomial_support_expansion:
  "p = (\<Sum>n\<in>polynomial_support p. monom (coeff p n) n)"
proof -
  have "(\<Sum>n\<in>polynomial_support p. monom (coeff p n) n) =
    (\<Sum>n\<le>degree p. monom (coeff p n) n)"
    by (rule sum.mono_neutral_cong_left) (auto simp: polynomial_support_def dest: le_degree)
  then show ?thesis by (simp add: poly_as_sum_of_monoms)
qed
lemma pcompose_power:
  "pcompose (p^n) q = (pcompose p q)^n"
  for p q :: "complex poly"
  by (induction n) (simp_all add: pcompose_1 pcompose_mult)
lemma monomial_translate_coeff:
  "coeff (pcompose (monom a n) [:c,1:]) j = a * (of_nat (n choose j) * c^(n-j))"
  for a c :: complex
proof (cases "j\<le>n")
  case True
  then show ?thesis by (simp add: monom_altdef pcompose_smult pcompose_power pcompose_pCons
      coeff_linear_poly_power)
next
  case False
  then have above: "n<j" by simp
  have degree: "degree ([:c,1:]^n) \<le> n"
    using degree_power_le[of "[:c,1:]" n] by simp
  show ?thesis using above degree
    by (simp add: monom_altdef pcompose_smult pcompose_power pcompose_pCons coeff_eq_0
        binomial_eq_0)
qed
lemma polynomial_translate_coeff_finset:
  "coeff (pcompose p [:c,1:]) j =
    (\<Sum>n\<in>polynomial_support p. coeff p n * (of_nat (n choose j)*c^(n-j)))"
proof -
  have "coeff (pcompose p [:c,1:]) j =
    coeff (pcompose (\<Sum>n\<in>polynomial_support p. monom (coeff p n) n) [:c,1:]) j"
    by (simp only: polynomial_support_expansion[symmetric])
  then show ?thesis by (simp add: pcompose_sum coeff_sum monomial_translate_coeff)
qed
lemma ramified_face_polynomial_support_subset:
  "polynomial_support (ramified_face_polynomial l T r k) \<subseteq> Poly_Mapping.keys (ramified_pbw_coeffs l T)"
  by (auto simp: polynomial_support_def ramified_face_polynomial_coeff
      ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)
lemma ramified_cut_aut_face_polynomial_eq_translate:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    and upper: "\<And>n. laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n)
      (r-ramified_cut_exponent l rho sigma*int n)"
  shows "ramified_face_polynomial l (ramified_cut_aut l rho sigma c T) r (ramified_cut_exponent l rho sigma) =
    pcompose (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)) [:c,1:]"
proof (rule poly_eqI)
  fix j
  let ?p = "ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)"
  have expansion: "(\<Sum>n\<in>polynomial_support ?p. coeff ?p n * (of_nat (n choose j)*c^(n-j))) =
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T). coeff ?p n * (of_nat (n choose j)*c^(n-j)))"
    by (rule sum.mono_neutral_cong_left[OF _ ramified_face_polynomial_support_subset])
       (auto simp: polynomial_support_def)
  have expansion': "(\<Sum>n\<in>polynomial_support ?p.
      ramified_pbw_coeff l T (r-ramified_cut_exponent l rho sigma*int n) n * (of_nat (n choose j)*c^(n-j))) =
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      ramified_pbw_coeff l T (r-ramified_cut_exponent l rho sigma*int n) n * (of_nat (n choose j)*c^(n-j)))"
    using expansion by (simp only: ramified_face_polynomial_coeff)
  show "coeff (ramified_face_polynomial l (ramified_cut_aut l rho sigma c T) r
      (ramified_cut_exponent l rho sigma)) j = coeff (pcompose ?p [:c,1:]) j"
    by (simp only: ramified_face_polynomial_coeff
      ramified_cut_aut_edge_coeff_finset[OF assms(1,2,3,4,5) upper]
      polynomial_translate_coeff_finset ramified_face_polynomial_coeff expansion')
qed

section \<open>Ramified Shear PBW Support\<close>

lemma ramified_cut_weight_factor:
  "rho dvd int l \<Longrightarrow> ramified_weight l rho sigma (i,j) =
    rho*(i+ramified_cut_exponent l rho sigma*int j)"
  by (simp only: ramified_weight_def fst_conv snd_conv distrib_left mult.assoc[symmetric]
      ramified_cut_exponent_weight)

lemma ramified_cut_upper_of_weight_upper:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l"
    and weight: "\<And>i j. (i,j)\<in>ramified_pbw_support l T \<Longrightarrow>
      ramified_weight l rho sigma (i,j)\<le>rho*r"
  shows "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n)
    (r-ramified_cut_exponent l rho sigma*int n)"
proof (unfold laurent_upper_def, intro ballI)
  fix i assume "i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n)"
  then have member: "(i,n)\<in>ramified_pbw_support l T"
    by (simp add: ramified_pbw_support_mem_iff[OF assms(1,2)]
      ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)
  have "rho*(i+ramified_cut_exponent l rho sigma*int n)\<le>rho*r"
    using weight[OF member] by (simp only: ramified_cut_weight_factor[OF assms(4)])
  then have "i+ramified_cut_exponent l rho sigma*int n\<le>r" using assms(3) by simp
  then show "i\<le>r-ramified_cut_exponent l rho sigma*int n" by arith
qed

lemma ramified_cut_aut_laurent_upper:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    and upper: "\<And>n. laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n)
      (r-ramified_cut_exponent l rho sigma*int n)"
  shows "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l (ramified_cut_aut l rho sigma c T)) j)
    (r-ramified_cut_exponent l rho sigma*int j)"
proof -
  let ?k = "ramified_cut_exponent l rho sigma"
  have atom: "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) n *
    Poly_Mapping.lookup (ramified_shift_pbw_power l (ramified_cut_shift l rho sigma c) n) j)
    (r-?k*int j)" for n
    using laurent_upper_mul[OF upper[of n]
      ramified_cut_power_upper[OF assms(1,3,4,5), of c n j]]
    by (simp add: algebra_simps)
  show ?thesis
    by (simp only: ramified_cut_aut_pbw_coeffs_sum[OF assms(1,2)] ramified_shear_pbw_sum_def
      Poly_Mapping.lookup_sum ramified_coeff_left_linear_apply)
       (rule laurent_upper_finset_sum; simp add: atom)
qed

lemma ramified_cut_aut_weight_upper:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    and weight: "\<And>u n. (u,n)\<in>ramified_pbw_support l T \<Longrightarrow>
      ramified_weight l rho sigma (u,n)\<le>rho*r"
    and member: "(i,j)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T)"
  shows "ramified_weight l rho sigma (i,j)\<le>rho*r"
proof -
  have upper: "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l (ramified_cut_aut l rho sigma c T)) j)
    (r-ramified_cut_exponent l rho sigma*int j)"
    by (rule ramified_cut_aut_laurent_upper[OF assms(1,2,3,4,5)])
       (rule ramified_cut_upper_of_weight_upper[OF assms(1,2,3,4) weight])
  have nonzero: "Poly_Mapping.lookup
    (Poly_Mapping.lookup (ramified_pbw_coeffs l (ramified_cut_aut l rho sigma c T)) j) i\<noteq>0"
    using member by (simp add: ramified_pbw_support_mem_iff[OF assms(1)
      ramified_cut_aut_mem[OF assms(1,2)]] ramified_pbw_coeff_def)
  have bound: "i\<le>r-ramified_cut_exponent l rho sigma*int j"
    using upper nonzero unfolding laurent_upper_def by (simp add: Poly_Mapping.in_keys_iff)
  then have "i+ramified_cut_exponent l rho sigma*int j\<le>r" by arith
  then have "rho*(i+ramified_cut_exponent l rho sigma*int j)\<le>rho*r"
    by (rule mult_left_mono) (use assms(3) in simp)
  then show ?thesis by (simp only: ramified_cut_weight_factor[OF assms(4)])
qed

lemma ramified_cut_aut_face_eq_translate_of_weight_upper:
  "0<l \<Longrightarrow> T\<in>ramified_operator_algebra l \<Longrightarrow> 0<rho \<Longrightarrow> rho dvd int l \<Longrightarrow>
   0<rho+sigma \<Longrightarrow>
   (\<And>i j. (i,j)\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma (i,j)\<le>rho*r) \<Longrightarrow>
   ramified_face_polynomial l (ramified_cut_aut l rho sigma c T) r (ramified_cut_exponent l rho sigma) =
   pcompose (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)) [:c,1:]"
  by (intro ramified_cut_aut_face_polynomial_eq_translate ramified_cut_upper_of_weight_upper)
    assumption+

lemma ramified_cut_aut_face_nonempty_of_weight_point:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    and member: "(i,j)\<in>ramified_pbw_support l T"
    and top: "ramified_weight l rho sigma (i,j)=rho*r"
    and weight: "\<And>u n. (u,n)\<in>ramified_pbw_support l T \<Longrightarrow>
      ramified_weight l rho sigma (u,n)\<le>rho*r"
  shows "\<exists>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<and>
    ramified_weight l rho sigma (u,n)=rho*r"
proof -
  let ?U = "ramified_cut_aut l rho sigma c T"
  let ?k = "ramified_cut_exponent l rho sigma"
  have nonzero: "ramified_face_polynomial l ?U r ?k\<noteq>0"
    by (simp only: ramified_cut_aut_face_eq_translate_of_weight_upper[OF assms(1,2,3,4,5) weight])
       (rule ramified_cut_face_translate_ne_zero_of_weight_point[OF assms(1,2,3,4) member top])
  then obtain n where occupied: "coeff (ramified_face_polynomial l ?U r ?k) n\<noteq>0"
    by (metis poly_eqI coeff_0)
  have support: "(r-?k*int n,n)\<in>ramified_pbw_support l ?U"
    using occupied by (simp add: ramified_face_polynomial_coeff
      ramified_pbw_support_mem_iff[OF assms(1) ramified_cut_aut_mem[OF assms(1,2)]])
  have eq: "ramified_weight l rho sigma (r-?k*int n,n)=rho*r"
    by (simp only: ramified_cut_weight_factor[OF assms(4)]) simp
  show ?thesis using support eq by blast
qed

lemma ramified_cut_aut_preserves_max_weight_data:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    "(i,j)\<in>ramified_pbw_support l T" "ramified_weight l rho sigma (i,j)=rho*r"
    and weight: "\<And>u n. (u,n)\<in>ramified_pbw_support l T \<Longrightarrow>
      ramified_weight l rho sigma (u,n)\<le>rho*r"
  shows "(\<exists>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<and>
    ramified_weight l rho sigma (u,n)=rho*r) \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<longrightarrow>
      ramified_weight l rho sigma (u,n)\<le>rho*r)"
  using ramified_cut_aut_face_nonempty_of_weight_point[OF assms(1,2,3,4,5,6,7) weight]
    ramified_cut_aut_weight_upper[OF assms(1,2,3,4,5) weight]
  by blast

section \<open>Ramified Canonical Face Max\<close>

definition laurent_top_exponent :: "ramified_laurent \<Rightarrow> int" where
  "laurent_top_exponent f = (if Poly_Mapping.keys f={} then 0 else Max (Poly_Mapping.keys f))"

lemma laurent_top_exponent_upper:
  "i\<in>Poly_Mapping.keys f \<Longrightarrow> i\<le>laurent_top_exponent f"
  by (auto simp: laurent_top_exponent_def intro: Max_ge)

lemma laurent_top_exponent_mem:
  "f\<noteq>0 \<Longrightarrow> laurent_top_exponent f\<in>Poly_Mapping.keys f"
  by (simp add: laurent_top_exponent_def Poly_Mapping.keys_eq_empty Max_in)

definition ramified_pbw_top_laurent ::
  "nat \<Rightarrow> laurent_operator \<Rightarrow> nat \<Rightarrow> int" where
  "ramified_pbw_top_laurent l T j = laurent_top_exponent (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j)"

lemma ramified_pbw_top_laurent_upper:
  "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j) (ramified_pbw_top_laurent l T j)"
  by (simp add: laurent_upper_def ramified_pbw_top_laurent_def laurent_top_exponent_upper)

lemma ramified_pbw_top_laurent_mem:
  "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<Longrightarrow>
   ramified_pbw_top_laurent l T j\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j)"
  by (unfold ramified_pbw_top_laurent_def; rule laurent_top_exponent_mem)
     (simp add: Poly_Mapping.in_keys_iff)

lemma ramified_pbw_top_laurent_support:
  "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<Longrightarrow>
   (ramified_pbw_top_laurent l T j,j)\<in>ramified_pbw_support l T"
  by (auto simp: ramified_pbw_support_def intro!: bexI[where x=j]
      image_eqI[where x="ramified_pbw_top_laurent l T j"] ramified_pbw_top_laurent_mem)

lemma ramified_pbw_support_nonempty_of_ne_zero:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "T\<noteq>0"
  shows "ramified_pbw_support l T\<noteq>{}"
proof
  assume empty: "ramified_pbw_support l T={}"
  have "Poly_Mapping.keys (ramified_pbw_coeffs l T)={}"
    using ramified_pbw_top_laurent_support[of _ l T] empty by blast
  then have "ramified_pbw_coeffs l T=0" by simp
  then have "T=0" using ramified_pbw_coeffs_eval[OF assms(1,2)] by simp
  then show False using assms(3) by contradiction
qed

lemma ramified_exact_pair_support_nonempty:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "laurent_comp P Q-laurent_comp Q P=id"
  shows "ramified_pbw_support l P\<noteq>{} \<and> ramified_pbw_support l Q\<noteq>{}"
proof -
  have nzid: "(id::laurent_operator)\<noteq>0"
    by (metis id_apply zero_fun_def zero_neq_one)
  have linP: "laurent_linear P" by (rule ramified_operator_algebra_linear[OF assms(2)])
  have linQ: "laurent_linear Q" by (rule ramified_operator_algebra_linear[OF assms(3)])
  have P: "P\<noteq>0" using assms(4) nzid linQ
    by (auto simp: laurent_comp_zero_left laurent_comp_zero_right)
  have Q: "Q\<noteq>0" using assms(4) nzid linP
    by (auto simp: laurent_comp_zero_left laurent_comp_zero_right)
  show ?thesis by (intro conjI ramified_pbw_support_nonempty_of_ne_zero[OF assms(1)])
    (rule assms(2) assms(3) P Q)+
qed

lemma exists_ramified_pbw_support_max_weight:
  assumes "ramified_pbw_support l T\<noteq>{}"
  shows "\<exists>A. (\<exists>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p=A) \<and>
    (\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>A)"
proof -
  let ?W = "image (ramified_weight l rho sigma) (ramified_pbw_support l T)"
  have fin: "finite ?W" by (simp add: ramified_pbw_support_finite)
  have ne: "?W\<noteq>{}" using assms by simp
  have "Max ?W\<in>?W" by (rule Max_in[OF fin ne])
  moreover have "\<And>p. p\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma p\<le>Max ?W"
    by (rule Max_ge[OF fin]) auto
  ultimately show ?thesis
    by (intro exI[where x="Max ?W"] conjI) (auto simp: image_iff)
qed

lemma ramified_weight_deg_eq_of_attained_upper:
  assumes "\<exists>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p=A"
    "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>A"
  shows "ramified_weight_deg l rho sigma T=A"
proof -
  let ?W = "image (ramified_weight l rho sigma) (ramified_pbw_support l T)"
  have fin: "finite ?W" by (simp add: ramified_pbw_support_finite)
  have mem: "A\<in>?W" using assms(1) by blast
  have eq: "Max ?W=A"
    by (intro antisym Max.boundedI[OF fin] Max.coboundedI[OF fin mem])
       (use assms(2) mem in auto)
  show ?thesis using assms(1) eq by (auto simp: ramified_weight_deg_def)
qed

lemma exists_ramified_canonical_face_endpoint:
  assumes "0<rho" "ramified_pbw_support l T\<noteq>{}"
  shows "\<exists>A N. N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
    (\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      rho*ramified_pbw_top_laurent l T j+int l*sigma*int j\<le>A) \<and>
    rho*ramified_pbw_top_laurent l T N+int l*sigma*int N=A \<and>
    (\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=A \<longrightarrow> j\<le>N) \<and>
    ramified_pbw_top_laurent l T N\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) N) \<and>
    ramified_weight_deg l rho sigma T=A"
proof -
  obtain A p where p: "p\<in>ramified_pbw_support l T" "ramified_weight l rho sigma p=A"
    and upper: "\<forall>q\<in>ramified_pbw_support l T. ramified_weight l rho sigma q\<le>A"
    using exists_ramified_pbw_support_max_weight[OF assms(2), of rho sigma] by blast
  let ?F = "{q\<in>ramified_pbw_support l T. ramified_weight l rho sigma q=A}"
  let ?O = "image snd ?F"
  have fin: "finite ?O" by (simp add: ramified_pbw_support_finite)
  have ne: "?O\<noteq>{}" using p by blast
  obtain q where q: "q\<in>?F" "snd q=Max ?O"
    using Max_in[OF fin ne] by (elim imageE) auto
  let ?N = "snd q"
  have key: "?N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    using q(1) by (auto simp: ramified_pbw_support_def)
  have qi: "fst q\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) ?N)"
    using q(1) by (auto simp: ramified_pbw_support_def)
  have low: "fst q\<le>ramified_pbw_top_laurent l T ?N"
    using laurent_top_exponent_upper[OF qi] by (simp add: ramified_pbw_top_laurent_def)
  have top: "(ramified_pbw_top_laurent l T ?N,?N)\<in>ramified_pbw_support l T"
    by (rule ramified_pbw_top_laurent_support[OF key])
  have high: "rho*ramified_pbw_top_laurent l T ?N\<le>rho*fst q"
    using upper top q(1) by (auto simp: ramified_weight_def)
  have equal: "ramified_pbw_top_laurent l T ?N=fst q"
    using high low assms(1) by simp
  have topA: "rho*ramified_pbw_top_laurent l T ?N+int l*sigma*int ?N=A"
    using q(1) by (simp add: equal ramified_weight_def)
  have allupper: "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    rho*ramified_pbw_top_laurent l T j+int l*sigma*int j\<le>A"
  proof (intro ballI)
    fix j assume "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    then have "(ramified_pbw_top_laurent l T j,j)\<in>ramified_pbw_support l T"
      by (rule ramified_pbw_top_laurent_support)
    then show "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j\<le>A"
      using upper by (auto simp: ramified_weight_def)
  qed
  have maxN: "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=A \<longrightarrow> j\<le>?N"
  proof (intro ballI impI)
    fix j assume j: "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
      "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=A"
    have "j\<in>?O" using ramified_pbw_top_laurent_support[OF j(1)] j(2)
      by (force simp: ramified_weight_def)
    then show "j\<le>?N" using Max_ge[OF fin] q(2) by metis
  qed
  have degree: "ramified_weight_deg l rho sigma T=A"
    by (rule ramified_weight_deg_eq_of_attained_upper) (use p upper in blast)+
  show ?thesis
    by (intro exI[where x=A] exI[where x="?N"] conjI)
       (rule key allupper topA maxN ramified_pbw_top_laurent_mem[OF key] degree)+
qed

section \<open>Ramified Top Face Polynomial\<close>

definition ramified_top_face_polynomial ::
  "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> laurent_operator \<Rightarrow> complex poly" where
  "ramified_top_face_polynomial l rho sigma T =
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      monom (if rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T
        then ramified_pbw_coeff l T (ramified_pbw_top_laurent l T j) j else 0) j)"

lemma ramified_top_face_polynomial_coeff:
  "coeff (ramified_top_face_polynomial l rho sigma T) j =
    (if j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) then
     if rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T
     then ramified_pbw_coeff l T (ramified_pbw_top_laurent l T j) j else 0 else 0)"
  by (simp add: ramified_top_face_polynomial_def coeff_sum)

lemma ramified_top_face_polynomial_mem_support_iff:
  "j\<in>polynomial_support (ramified_top_face_polynomial l rho sigma T) \<longleftrightarrow>
    j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
    rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T"
  using ramified_pbw_top_laurent_mem[of j l T]
  by (auto simp: polynomial_support_def ramified_top_face_polynomial_coeff
      ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)

lemma ramified_top_face_polynomial_support:
  "polynomial_support (ramified_top_face_polynomial l rho sigma T) =
    {j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
     rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T}"
  by (auto simp: ramified_top_face_polynomial_mem_support_iff)

lemma ramified_top_face_polynomial_coeff_of_mem_support:
  "j\<in>polynomial_support (ramified_top_face_polynomial l rho sigma T) \<Longrightarrow>
   coeff (ramified_top_face_polynomial l rho sigma T) j =
   ramified_pbw_coeff l T (ramified_pbw_top_laurent l T j) j"
  by (simp add: ramified_top_face_polynomial_mem_support_iff ramified_top_face_polynomial_coeff)

lemma ramified_top_face_polynomial_ne_zero:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "T\<noteq>0"
  shows "ramified_top_face_polynomial l rho sigma T\<noteq>0"
proof -
  obtain A N where N: "N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    "rho*ramified_pbw_top_laurent l T N+int l*sigma*int N=A"
    "ramified_weight_deg l rho sigma T=A"
    using exists_ramified_canonical_face_endpoint[OF assms(3)
      ramified_pbw_support_nonempty_of_ne_zero[OF assms(1,2,4)], of sigma] by blast
  have "N\<in>polynomial_support (ramified_top_face_polynomial l rho sigma T)"
    using N by (simp add: ramified_top_face_polynomial_mem_support_iff)
  then show ?thesis by (auto simp: polynomial_support_def)
qed

lemma ramified_top_face_polynomial_nat_degree_of_endpoint:
  assumes "N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    "rho*ramified_pbw_top_laurent l T N+int l*sigma*int N=ramified_weight_deg l rho sigma T"
    "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
      rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T \<longrightarrow> j\<le>N"
  shows "degree (ramified_top_face_polynomial l rho sigma T)=N"
proof (rule antisym)
  show "degree (ramified_top_face_polynomial l rho sigma T)\<le>N"
  proof (rule degree_le, intro allI impI)
    fix j assume "N<j"
    then have "j\<notin>polynomial_support (ramified_top_face_polynomial l rho sigma T)"
      using assms(3) by (auto simp: ramified_top_face_polynomial_mem_support_iff)
    then show "coeff (ramified_top_face_polynomial l rho sigma T) j=0"
      by (simp add: polynomial_support_def)
  qed
  have "coeff (ramified_top_face_polynomial l rho sigma T) N\<noteq>0"
    using ramified_top_face_polynomial_mem_support_iff[of N l rho sigma T] assms(1,2)
    by (simp only: polynomial_support_def mem_Collect_eq)
  then show "N\<le>degree (ramified_top_face_polynomial l rho sigma T)" by (rule le_degree)
qed

section \<open>Ramified Top Face Weight\<close>

lemma ramified_face_point_top_laurent_at_order:
  assumes "0<rho" "B\<in>ramified_pbw_support l T"
    "ramified_weight l rho sigma B=ramified_weight_deg l rho sigma T"
    "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma T"
  shows "snd B\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
    ramified_pbw_top_laurent l T (snd B)=fst B \<and>
    ramified_weight l rho sigma (ramified_pbw_top_laurent l T (snd B),snd B)=ramified_weight_deg l rho sigma T"
proof -
  have key: "snd B\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
    and atom: "fst B\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l T) (snd B))"
    using assms(2) by (auto simp: ramified_pbw_support_def)
  have low: "fst B\<le>ramified_pbw_top_laurent l T (snd B)"
    using laurent_top_exponent_upper[OF atom] by (simp add: ramified_pbw_top_laurent_def)
  have top: "(ramified_pbw_top_laurent l T (snd B),snd B)\<in>ramified_pbw_support l T"
    by (rule ramified_pbw_top_laurent_support[OF key])
  have "rho*ramified_pbw_top_laurent l T (snd B)\<le>rho*fst B"
    using assms(3,4) top by (auto simp: ramified_weight_def)
  then have eq: "ramified_pbw_top_laurent l T (snd B)=fst B"
    using low assms(1) by simp
  show ?thesis using key eq assms(3) by simp
qed

lemma ramified_top_face_polynomial_eq_cut_face:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l"
    "ramified_weight_deg l rho sigma T=rho*r"
    "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma T"
  shows "ramified_top_face_polynomial l rho sigma T=
    ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)"
proof (rule poly_eqI)
  fix j
  let ?k = "ramified_cut_exponent l rho sigma"
  show "coeff (ramified_top_face_polynomial l rho sigma T) j =
    coeff (ramified_face_polynomial l T r ?k) j"
  proof (cases "j\<in>polynomial_support (ramified_top_face_polynomial l rho sigma T)")
    case True
    then have top:
      "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T"
      by (simp add: ramified_top_face_polynomial_mem_support_iff)
    have weight: "ramified_weight l rho sigma (ramified_pbw_top_laurent l T j,j)=rho*r"
      using top assms(5) by (simp add: ramified_weight_def)
    have index: "ramified_pbw_top_laurent l T j=r-?k*int j"
      by (rule ramified_cut_weight_point_index[OF assms(3,4) weight])
    show ?thesis using ramified_top_face_polynomial_coeff_of_mem_support[OF True] index
      by (simp add: ramified_face_polynomial_coeff)
  next
    case False
    then have zero: "coeff (ramified_top_face_polynomial l rho sigma T) j=0"
      by (simp add: polynomial_support_def)
    have facezero: "ramified_pbw_coeff l T (r-?k*int j) j=0"
    proof (rule ccontr)
      assume nonzero: "ramified_pbw_coeff l T (r-?k*int j) j\<noteq>0"
      have atom: "(r-?k*int j,j)\<in>ramified_pbw_support l T"
        using nonzero by (simp add: ramified_pbw_support_mem_iff[OF assms(1,2)])
      have weight: "ramified_weight l rho sigma (r-?k*int j,j)=ramified_weight_deg l rho sigma T"
        using ramified_cut_weight_factor[OF assms(4), where i="r-?k*int j" and j=j and sigma=sigma]
          assms(5)
        by simp
      have lifted: "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
        ramified_weight l rho sigma (ramified_pbw_top_laurent l T j,j)=ramified_weight_deg l rho sigma T"
        using ramified_face_point_top_laurent_at_order[OF assms(3) atom weight assms(6)] by auto
      then have "j\<in>polynomial_support (ramified_top_face_polynomial l rho sigma T)"
        by (simp add: ramified_top_face_polynomial_mem_support_iff ramified_weight_def)
      then show False using False by contradiction
    qed
    show ?thesis by (simp add: zero facezero ramified_face_polynomial_coeff)
  qed
qed

lemma ramified_cut_aut_weight_deg_eq:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l"
    "0<rho+sigma" "P\<noteq>0"
  shows "ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c P)=ramified_weight_deg l rho sigma P"
proof -
  obtain A p where p: "p\<in>ramified_pbw_support l P" "ramified_weight l rho sigma p=A"
    and upper: "\<forall>q\<in>ramified_pbw_support l P. ramified_weight l rho sigma q\<le>A"
    using exists_ramified_pbw_support_max_weight[OF
      ramified_pbw_support_nonempty_of_ne_zero[OF assms(1,2,6)], of rho sigma] by blast
  obtain i j where ij: "p=(i,j)" by (cases p) auto
  let ?r = "i+ramified_cut_exponent l rho sigma*int j"
  have wt: "ramified_weight l rho sigma (i,j)=rho*?r"
    by (rule ramified_cut_weight_factor[OF assms(4)])
  have A: "A=rho*?r" using p(2) ij wt by simp
  have data: "(\<exists>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<and>
      ramified_weight l rho sigma (u,n)=rho*?r) \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<longrightarrow>
      ramified_weight l rho sigma (u,n)\<le>rho*?r)"
    by (rule ramified_cut_aut_preserves_max_weight_data[OF assms(1,2,3,4,5)])
       (use p ij wt upper A in auto)
  have old: "ramified_weight_deg l rho sigma P=A"
    by (rule ramified_weight_deg_eq_of_attained_upper) (use p upper in blast)+
  have new: "ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c P)=rho*?r"
    by (rule ramified_weight_deg_eq_of_attained_upper) (use data in auto)+
  show ?thesis by (simp add: old new A)
qed

section \<open>Ramified Shear Top Face\<close>

lemma ramified_top_face_polynomial_zero:
  "0<l \<Longrightarrow> ramified_top_face_polynomial l rho sigma 0=0"
  by (simp add: ramified_top_face_polynomial_def ramified_pbw_coeffs_zero)

lemma ramified_weight_deg_upper:
  "p\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma T"
  by (auto simp: ramified_weight_deg_def intro: Max_ge simp: ramified_pbw_support_finite)

lemma ramified_cut_aut_top_face_eq_translate:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    "(i,j)\<in>ramified_pbw_support l T" "ramified_weight l rho sigma (i,j)=rho*r"
    "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>rho*r"
  shows "ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c T)=rho*r \<and>
    ramified_top_face_polynomial l rho sigma (ramified_cut_aut l rho sigma c T)=
      pcompose (ramified_top_face_polynomial l rho sigma T) [:c,1:]"
proof -
  let ?U = "ramified_cut_aut l rho sigma c T"
  have old: "ramified_weight_deg l rho sigma T=rho*r"
    by (rule ramified_weight_deg_eq_of_attained_upper) (use assms(6,7,8) in blast)+
  have data: "(\<exists>u n. (u,n)\<in>ramified_pbw_support l ?U \<and>
      ramified_weight l rho sigma (u,n)=rho*r) \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l ?U \<longrightarrow>ramified_weight l rho sigma (u,n)\<le>rho*r)"
    by (rule ramified_cut_aut_preserves_max_weight_data[OF assms(1,2,3,4,5,6,7)])
       (use assms(8) in auto)
  have new: "ramified_weight_deg l rho sigma ?U=rho*r"
    by (rule ramified_weight_deg_eq_of_attained_upper) (use data in auto)+
  have oldface: "ramified_top_face_polynomial l rho sigma T=
    ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)"
    by (rule ramified_top_face_polynomial_eq_cut_face[OF assms(1,2,3,4) old])
       (simp add: old assms(8))
  have newface: "ramified_top_face_polynomial l rho sigma ?U=
    ramified_face_polynomial l ?U r (ramified_cut_exponent l rho sigma)"
    by (rule ramified_top_face_polynomial_eq_cut_face[OF assms(1)
      ramified_cut_aut_mem[OF assms(1,2)] assms(3,4) new]) (use data new in auto)
  have translation: "ramified_face_polynomial l ?U r (ramified_cut_exponent l rho sigma)=
    pcompose (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)) [:c,1:]"
    by (rule ramified_cut_aut_face_eq_translate_of_weight_upper[OF assms(1,2,3,4,5)])
       (use assms(8) in auto)
  show ?thesis by (simp add: new oldface newface translation)
qed

lemma ramified_cut_aut_top_face_eq_translate_of_weight:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma"
    "T\<noteq>0" "ramified_weight_deg l rho sigma T=rho*r"
  shows "ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c T)=rho*r \<and>
    ramified_top_face_polynomial l rho sigma (ramified_cut_aut l rho sigma c T)=
      pcompose (ramified_top_face_polynomial l rho sigma T) [:c,1:]"
proof -
  obtain A p where p: "p\<in>ramified_pbw_support l T" "ramified_weight l rho sigma p=A"
    and upper: "\<forall>q\<in>ramified_pbw_support l T. ramified_weight l rho sigma q\<le>A"
    using exists_ramified_pbw_support_max_weight[OF
      ramified_pbw_support_nonempty_of_ne_zero[OF assms(1,2,6)], of rho sigma] by blast
  have A: "A=rho*r"
    using ramified_weight_deg_eq_of_attained_upper[of l T rho sigma A] p upper assms(7) by blast
  obtain i j where ij: "p=(i,j)" by (cases p) auto
  show ?thesis by (rule ramified_cut_aut_top_face_eq_translate[OF assms(1,2,3,4,5)])
    (use p ij A upper in auto)
qed
lemma ramified_cut_aut_top_face_translate:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "0<rho" "rho dvd int l" "0<rho+sigma" "T\<noteq>0"
  shows "ramified_top_face_polynomial l rho sigma (ramified_cut_aut l rho sigma c T)=
    pcompose (ramified_top_face_polynomial l rho sigma T) [:c,1:]"
proof -
  obtain A p where p: "p\<in>ramified_pbw_support l T" "ramified_weight l rho sigma p=A"
    and upper: "\<forall>q\<in>ramified_pbw_support l T. ramified_weight l rho sigma q\<le>A"
    using exists_ramified_pbw_support_max_weight[OF
      ramified_pbw_support_nonempty_of_ne_zero[OF assms(1,2,6)], of rho sigma] by blast
  obtain i j where ij: "p=(i,j)" by (cases p) auto
  let ?r = "i+ramified_cut_exponent l rho sigma*int j"
  have wt: "ramified_weight l rho sigma (i,j)=rho*?r"
    by (rule ramified_cut_weight_factor[OF assms(4)])
  have A: "A=rho*?r" using p(2) ij wt by simp
  have result: "ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c T)=rho*?r \<and>
    ramified_top_face_polynomial l rho sigma (ramified_cut_aut l rho sigma c T)=
    pcompose (ramified_top_face_polynomial l rho sigma T) [:c,1:]"
    by (rule ramified_cut_aut_top_face_eq_translate[OF assms(1,2,3,4,5)])
       (use p ij wt upper A in auto)
  show ?thesis using result by blast
qed

lemma ramified_cut_aut_source_companion:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "F\<in>ramified_operator_algebra l"
    "0<rho" "rho dvd int l" "0<rho+sigma" "P\<noteq>0" "F\<noteq>0"
    "ramified_weight_deg l rho sigma P=rho*r"
    "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
    "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
    "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
  shows "ramified_cut_aut l rho sigma c F\<noteq>0 \<and>
    ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c F)=int l*(rho+sigma) \<and>
    ramified_weight_deg l rho sigma (laurent_comp (ramified_cut_aut l rho sigma c P) (ramified_cut_aut l rho sigma c F)-
      laurent_comp (ramified_cut_aut l rho sigma c F) (ramified_cut_aut l rho sigma c P))=
      ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c P) \<and>
    ramified_top_face_polynomial l rho sigma (laurent_comp (ramified_cut_aut l rho sigma c P) (ramified_cut_aut l rho sigma c F)-
      laurent_comp (ramified_cut_aut l rho sigma c F) (ramified_cut_aut l rho sigma c P))=
      ramified_top_face_polynomial l rho sigma (ramified_cut_aut l rho sigma c P)"
proof -
  let ?C = "ramified_cut_aut l rho sigma c"
  let ?H = "laurent_comp P F-laurent_comp F P"
  have carrier: "?H\<in>ramified_operator_algebra l"
    by (intro ramified_algebra_diff ramified_algebra_comp) (rule assms(2) assms(3))+
  have Hne: "?H\<noteq>0"
    using assms(12) ramified_top_face_polynomial_ne_zero[OF assms(1,2,4,7)]
      ramified_top_face_polynomial_zero[OF assms(1), of rho sigma] by auto
  have hom: "ramified_alg_hom_on l ?C"
    by (simp add: ramified_cut_aut_def ramified_shear_hom_carrier assms(1))
  have comm: "?C ?H=laurent_comp (?C P) (?C F)-laurent_comp (?C F) (?C P)"
    by (simp only: ramified_hom_diff[OF hom ramified_algebra_comp[OF assms(2,3)]
      ramified_algebra_comp[OF assms(3,2)]] ramified_hom_comp[OF hom assms(2,3)]
      ramified_hom_comp[OF hom assms(3,2)])
  have Fne: "?C F\<noteq>0"
  proof
    assume zero: "?C F=0"
    have inverse: "ramified_shear_hom l (-ramified_cut_shift l rho sigma c) (?C F)=F"
      using ramified_cut_aut_certificate[OF assms(1), of rho sigma c] assms(3)
      by (auto simp: ramified_alg_aut_on_def)
    have "F=0" using inverse zero
      by (simp add: ramified_shear_hom_def ramified_shear_candidate_zero_operator[OF assms(1)])
    then show False using assms(8) by contradiction
  qed
  have Pw: "ramified_weight_deg l rho sigma (?C P)=ramified_weight_deg l rho sigma P"
    by (rule ramified_cut_aut_weight_deg_eq[OF assms(1,2,4,5,6,7)])
  have Fw: "ramified_weight_deg l rho sigma (?C F)=ramified_weight_deg l rho sigma F"
    by (rule ramified_cut_aut_weight_deg_eq[OF assms(1,3,4,5,6,8)])
  have Hw: "ramified_weight_deg l rho sigma (?C ?H)=ramified_weight_deg l rho sigma ?H"
    by (rule ramified_cut_aut_weight_deg_eq[OF assms(1) carrier assms(4,5,6) Hne])
  have Pf: "ramified_top_face_polynomial l rho sigma (?C P)=
    pcompose (ramified_top_face_polynomial l rho sigma P) [:c,1:]"
    by (rule ramified_cut_aut_top_face_translate[OF assms(1,2,4,5,6,7)])
  have Hf: "ramified_top_face_polynomial l rho sigma (?C ?H)=
    pcompose (ramified_top_face_polynomial l rho sigma ?H) [:c,1:]"
    by (rule ramified_cut_aut_top_face_translate[OF assms(1) carrier assms(4,5,6) Hne])
  show ?thesis by (simp only: comm[symmetric] Fne Fw assms(10,11,12) Pw Hw Pf Hf) simp
qed

end
