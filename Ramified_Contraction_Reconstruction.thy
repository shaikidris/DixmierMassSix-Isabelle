theory Ramified_Contraction_Reconstruction
  imports Ramified_Cut_Top_Face
begin

text \<open>Ramified first contractions, endpoint coefficients, PBW right shifts and
reconstruction, and full weight filtering.\<close>

section \<open>Ramified First Contraction\<close>

primrec ramified_derivative_pbw_power ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> nat \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_derivative_pbw_power l f 0=Poly_Mapping.single 0 f"
| "ramified_derivative_pbw_power l f (Suc n)=ramified_derivative_left_linear l (ramified_derivative_pbw_power l f n)"

lemma ramified_derivative_pbw_power_eval:
  "ramified_normal_eval l (ramified_derivative_pbw_power l f n)=
    laurent_comp (ramified_derivative l ^^ n) (ramified_coeff_mul f)"
proof (induction n)
  case 0
  show ?case by (simp only: ramified_derivative_pbw_power.simps ramified_normal_eval_single
    funpow.simps(1) laurent_comp_id)
next
  case (Suc n)
  show ?case by (simp only: ramified_derivative_pbw_power.simps ramified_normal_eval_derivative_left
    Suc.IH laurent_comp_assoc[symmetric] laurent_comp_funpow_Suc) (simp add: comp_def)
qed

lemma ramified_derivative_pbw_power_zero_above:
  "n<j \<Longrightarrow> Poly_Mapping.lookup (ramified_derivative_pbw_power l f n) j=0"
proof (induction n arbitrary: j)
  case 0
  then show ?case
    by (simp add: ramified_derivative_pbw_power.simps Poly_Mapping.lookup_single when_def)
next
  case (Suc n)
  have "j\<noteq>0" "n<j-1" "n<j" using Suc.prems by presburger+
  then show ?case by (simp add: ramified_derivative_pbw_power.simps
    ramified_derivative_left_linear_apply Suc.IH
    laurent_linear_zero_apply[OF ramified_derivative_linear])
qed

lemma ramified_derivative_pbw_power_top:
  "Poly_Mapping.lookup (ramified_derivative_pbw_power l f n) n=f"
  by (induction n) (simp_all add: ramified_derivative_pbw_power.simps
      ramified_derivative_left_linear_apply ramified_derivative_pbw_power_zero_above
      Poly_Mapping.lookup_single when_def)

lemma ramified_derivative_pbw_power_next:
  "Poly_Mapping.lookup (ramified_derivative_pbw_power l f (Suc n)) n=
    laurent_smult (of_nat (Suc n)) (ramified_derivative l f)"
proof (induction n)
  case 0
  show ?case by (rule poly_mapping_eqI)
    (simp add: ramified_derivative_pbw_power.simps ramified_derivative_left_linear_apply
    Poly_Mapping.lookup_single when_def laurent_smult_lookup)
next
  case (Suc n)
  have rec: "Poly_Mapping.lookup (ramified_derivative_pbw_power l f (Suc (Suc n))) (Suc n)=
    laurent_smult (of_nat (Suc n)) (ramified_derivative l f)+ramified_derivative l f"
    by (subst ramified_derivative_pbw_power.simps(2))
      (simp only: ramified_derivative_left_linear_apply
      Suc_not_Zero if_False diff_Suc_1 Suc.IH ramified_derivative_pbw_power_top)
  show ?case unfolding rec
    by (rule poly_mapping_eqI)
       (simp add: Poly_Mapping.lookup_add laurent_smult_lookup algebra_simps)
qed

lemma ramified_derivative_power_coeff_carrier:
  "laurent_comp (ramified_derivative l ^^ n) (ramified_coeff_mul f)\<in>ramified_operator_algebra l"
proof -
  have coeffzero: "ramified_coeff_mul 0=0" by (rule ext) (simp add: ramified_coeff_mul_def)
  have power: "(ramified_derivative l ^^ n)\<in>ramified_operator_algebra l"
    using ramified_shift_pbw_power_carrier[where l=l and h=0 and n=n]
    by (simp add: ramified_shifted_Y_gen_def ramified_shifted_Y_def coeffzero)
  show ?thesis by (rule ramified_algebra_comp[OF power coeff_mem_ramified_operator_algebra])
qed

lemma ramified_pbw_coeffs_derivative_pow_coeff:
  "0<l \<Longrightarrow> ramified_pbw_coeffs l (laurent_comp (ramified_derivative l ^^ n) (ramified_coeff_mul f))=
    ramified_derivative_pbw_power l f n"
  by (intro ramified_pbw_coeffs_eq_of_eval ramified_derivative_power_coeff_carrier
      ramified_derivative_pbw_power_eval) assumption

lemma ramified_pbw_coeffs_derivative_pow_top:
  "0<l \<Longrightarrow>
   Poly_Mapping.lookup (ramified_pbw_coeffs l (laurent_comp (ramified_derivative l ^^ n) (ramified_coeff_mul f))) n=f"
  by (simp only: ramified_pbw_coeffs_derivative_pow_coeff ramified_derivative_pbw_power_top)

lemma ramified_pbw_coeffs_derivative_pow_next:
  "0<l \<Longrightarrow>
   Poly_Mapping.lookup (ramified_pbw_coeffs l (laurent_comp (ramified_derivative l ^^ Suc n) (ramified_coeff_mul f))) n=
   laurent_smult (of_nat (Suc n)) (ramified_derivative l f)"
  by (simp only: ramified_pbw_coeffs_derivative_pow_coeff ramified_derivative_pbw_power_next)

section \<open>Ramified Contraction Weight\<close>

lemmas laurent_upper_mul_for_contraction = laurent_upper_mul
lemmas laurent_upper_finset_sum_for_contraction = laurent_upper_finset_sum

lemma laurent_upper_double_sum_coeff_zero:
  assumes "finite S" "finite U"
    "\<And>a b. a\<in>S \<Longrightarrow> b\<in>U \<Longrightarrow> laurent_upper (F a b) B" "B<v"
  shows "Poly_Mapping.lookup (\<Sum>a\<in>S. \<Sum>b\<in>U. F a b) v=0"
  by (intro laurent_upper_coeff_zero_above[OF _ assms(4)]
    laurent_upper_finset_sum[OF assms(1)] laurent_upper_finset_sum[OF assms(2)])
    (use assms(3) in auto)

lemma ramified_weight_double_sum_coeff_zero:
  assumes "finite S" "finite U" "0<rho"
    "\<And>a b u. a\<in>S \<Longrightarrow> b\<in>U \<Longrightarrow> u\<in>Poly_Mapping.keys (F a b::ramified_laurent) \<Longrightarrow>
      ramified_weight l rho sigma (u,r)<W"
    "W\<le>ramified_weight l rho sigma (v,r)"
  shows "Poly_Mapping.lookup (\<Sum>a\<in>S. \<Sum>b\<in>U. F a b) v=0"
proof (rule laurent_upper_double_sum_coeff_zero[OF assms(1,2), where B="v-1"])
  fix a b assume ab: "a\<in>S" "b\<in>U"
  show "laurent_upper (F a b) (v-1)"
  proof (unfold laurent_upper_def, intro ballI)
    fix u assume u: "u\<in>Poly_Mapping.keys (F a b::ramified_laurent)"
    have "rho*u<rho*v" using assms(4)[OF ab u] assms(5)
      by (simp add: ramified_weight_def)
    then have "u<v" using assms(3) by simp
    then show "u\<le>v-1" by arith
  qed
next
  show "v-1<v" by simp
qed

lemma ramified_derivative_pbw_power_upper:
  assumes "laurent_upper f B"
  shows "laurent_upper (Poly_Mapping.lookup (ramified_derivative_pbw_power l f n) j)
    (B-int l*(int n-int j))"
proof (induction n arbitrary: j)
  case 0
  show ?case by (cases "j=0")
    (use assms in \<open>simp_all add: ramified_derivative_pbw_power.simps Poly_Mapping.lookup_single
      when_def laurent_upper_zero\<close>)
next
  case (Suc n)
  let ?B = "B-int l*(int (Suc n)-int j)"
  have previous: "laurent_upper (if j=0 then 0 else
      Poly_Mapping.lookup (ramified_derivative_pbw_power l f n) (j-1)) ?B"
  proof (cases "j=0")
    case True then show ?thesis by (simp add: laurent_upper_zero)
  next
    case False
    have cast: "int (j-1)=int j-1" using False by presburger
    have bound: "B-int l*(int n-int (j-1))=?B" by (subst cast) (simp add: algebra_simps)
    show ?thesis using Suc.IH[of "j-1"] by (simp only: False if_False bound)
  qed
  have deriv: "laurent_upper (ramified_derivative l
    (Poly_Mapping.lookup (ramified_derivative_pbw_power l f n) j)) ?B"
    using laurent_upper_derivative[OF Suc.IH[of j], where l=l]
    by (simp add: algebra_simps)
  show ?case by (subst ramified_derivative_pbw_power.simps(2))
    (simp only: ramified_derivative_left_linear_apply;
      rule laurent_upper_add[OF previous deriv])
qed

lemma laurent_upper_T:
  "laurent_upper (laurent_T u) u"
  by (simp add: laurent_upper_def laurent_T_def)

lemma ramified_derivative_pbw_power_monomial_exponent_upper:
  assumes "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_derivative_pbw_power l (laurent_T u) n) j)"
  shows "v\<le>u-int l*(int n-int j)"
proof -
  have bound:
    "laurent_upper (Poly_Mapping.lookup (ramified_derivative_pbw_power l (laurent_T u) n) j) (u-int l*(int n-int j))"
    by (rule ramified_derivative_pbw_power_upper[OF laurent_upper_T])
  show ?thesis using bound assms by (auto simp: laurent_upper_def)
qed

section \<open>Ramified Endpoint Coefficient\<close>

lemma laurent_upper_mul_coeff_at_sum:
  "laurent_upper f i \<Longrightarrow> laurent_upper g u \<Longrightarrow>
   i\<in>Poly_Mapping.keys f \<Longrightarrow>
   Poly_Mapping.lookup (f*g) (i+u)=Poly_Mapping.lookup f i*Poly_Mapping.lookup g u"
  by (rule laurent_upper_mul_edge)

lemma laurent_upper_smult:
  "laurent_upper f B \<Longrightarrow> laurent_upper (laurent_smult c f) B"
  by (auto simp: laurent_upper_def Poly_Mapping.in_keys_iff laurent_smult_lookup)

lemma ramified_first_contraction_extremal_coeff:
  assumes "laurent_upper f i" "laurent_upper g u"
    "i\<in>Poly_Mapping.keys f" "u\<in>Poly_Mapping.keys g"
  shows "Poly_Mapping.lookup (f*laurent_smult (of_nat j) (ramified_derivative l g)-
      g*laurent_smult (of_nat k) (ramified_derivative l f)) (i+u-int l)=
      ((of_nat j*of_int u-of_nat k*of_int i)/of_nat l::complex)*Poly_Mapping.lookup f i*Poly_Mapping.lookup g u"
proof -
  have dg: "laurent_upper (laurent_smult (of_nat j) (ramified_derivative l g)) (u-int l)"
    by (intro laurent_upper_smult laurent_upper_derivative assms(2))
  have df: "laurent_upper (laurent_smult (of_nat k) (ramified_derivative l f)) (i-int l)"
    by (intro laurent_upper_smult laurent_upper_derivative assms(1))
  have first: "Poly_Mapping.lookup (f*laurent_smult (of_nat j) (ramified_derivative l g)) (i+u-int l)=
    Poly_Mapping.lookup f i * (of_nat j*(of_int u/of_nat l)*Poly_Mapping.lookup g u)"
    using laurent_upper_mul_edge[OF assms(1) dg]
    by (simp add: ramified_derivative_lookup laurent_smult_lookup algebra_simps)
  have second: "Poly_Mapping.lookup (g*laurent_smult (of_nat k) (ramified_derivative l f)) (i+u-int l)=
    Poly_Mapping.lookup g u * (of_nat k*(of_int i/of_nat l)*Poly_Mapping.lookup f i)"
    using laurent_upper_mul_edge[OF assms(2) df]
    by (simp add: ramified_derivative_lookup laurent_smult_lookup algebra_simps)
  show ?thesis by (simp only: Poly_Mapping.lookup_minus first second)
    (simp add: algebra_simps diff_divide_distrib)
qed

lemma ramified_first_contraction_extremal_coeff_ne_zero:
  assumes "0<l" "laurent_upper f i" "laurent_upper g u"
    "i\<in>Poly_Mapping.keys f" "u\<in>Poly_Mapping.keys g"
    "(of_nat j*of_int u-of_nat k*of_int i::complex)\<noteq>0"
  shows "Poly_Mapping.lookup (f*laurent_smult (of_nat j) (ramified_derivative l g)-
    g*laurent_smult (of_nat k) (ramified_derivative l f)) (i+u-int l)\<noteq>0"
  by (subst ramified_first_contraction_extremal_coeff[OF assms(2,3,4,5)])
     (use assms(1,4,5,6) in \<open>simp add: Poly_Mapping.in_keys_iff\<close>)

section \<open>Ramified PBW Right Shift\<close>

definition ramified_pbw_right_shift ::
  "ramified_pbw_coefficients \<Rightarrow> nat \<Rightarrow> ramified_pbw_coefficients" where
  "ramified_pbw_right_shift a k=(\<Sum>j\<in>Poly_Mapping.keys a. Poly_Mapping.single (j+k) (Poly_Mapping.lookup a j))"

lemma ramified_pbw_right_shift_lookup:
  "Poly_Mapping.lookup (ramified_pbw_right_shift a k) j =
    (if j<k then 0 else Poly_Mapping.lookup a (j-k))"
proof -
  have index: "\<And>u. u+k=j \<longleftrightarrow> k\<le>j \<and> u=j-k" by presburger
  show ?thesis by (cases "j<k"; cases "j-k\<in>Poly_Mapping.keys a")
    (simp_all add: ramified_pbw_right_shift_def Poly_Mapping.lookup_sum
      Poly_Mapping.lookup_single when_def index not_less Poly_Mapping.in_keys_iff)
qed

lemma ramified_pbw_right_shift_apply:
  "Poly_Mapping.lookup (ramified_pbw_right_shift a k) (j+k)=Poly_Mapping.lookup a j"
  by (simp add: ramified_pbw_right_shift_lookup)

lemma laurent_comp_funpow_add:
  "laurent_comp (D ^^ n) (D ^^ m) = (D::laurent_operator) ^^ (n+m)"
  by (rule ext) (simp add: laurent_comp_def funpow_add)

lemma ramified_normal_eval_right_shift:
  "ramified_normal_eval l (ramified_pbw_right_shift a k)=
    laurent_comp (ramified_normal_eval l a) (ramified_derivative l ^^ k)"
proof -
  have expanded: "ramified_normal_eval l (ramified_pbw_right_shift a k)=
    (\<Sum>j\<in>Poly_Mapping.keys a. laurent_comp (ramified_coeff_mul (Poly_Mapping.lookup a j))
       (ramified_derivative l ^^ (j+k)))"
    by (simp only: ramified_pbw_right_shift_def
        ramified_normal_eval_sum[OF Poly_Mapping.finite_keys]
      ramified_normal_eval_single)
  show ?thesis unfolding expanded by (simp only: ramified_normal_eval_def
    laurent_comp_sum_left[OF Poly_Mapping.finite_keys] laurent_comp_assoc laurent_comp_funpow_add)
qed

lemma ramified_derivative_power_carrier:
  "(ramified_derivative l ^^ n)\<in>ramified_operator_algebra l"
proof -
  have coeffzero: "ramified_coeff_mul 0=0" by (rule ext) (simp add: ramified_coeff_mul_def)
  show ?thesis using ramified_shift_pbw_power_carrier[where l=l and h=0 and n=n]
    by (simp add: ramified_shifted_Y_gen_def ramified_shifted_Y_def coeffzero)
qed

lemma ramified_pbw_coeffs_right_shift:
  assumes "0<l" "T\<in>ramified_operator_algebra l"
  shows "ramified_pbw_coeffs l (laurent_comp T (ramified_derivative l ^^ k))=
    ramified_pbw_right_shift (ramified_pbw_coeffs l T) k"
  by (intro ramified_pbw_coeffs_eq_of_eval[OF assms(1)]
      ramified_algebra_comp[OF assms(2) ramified_derivative_power_carrier])
     (simp only: ramified_normal_eval_right_shift ramified_pbw_coeffs_eval[OF assms])

definition ramified_pbw_atom ::
  "nat \<Rightarrow> ramified_laurent \<Rightarrow> nat \<Rightarrow> laurent_operator" where
  "ramified_pbw_atom l f n=laurent_comp (ramified_coeff_mul f) (ramified_derivative l ^^ n)"

lemma ramified_pbw_atom_carrier:
  "ramified_pbw_atom l f n\<in>ramified_operator_algebra l"
  by (unfold ramified_pbw_atom_def; intro ramified_algebra_comp
    coeff_mem_ramified_operator_algebra ramified_derivative_power_carrier)

lemma ramified_pbw_coeffs_atom_product_all:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) (r+m)=
    f*Poly_Mapping.lookup (ramified_derivative_pbw_power l g n) r"
proof -
  let ?A = "laurent_comp (ramified_derivative l ^^ n) (ramified_coeff_mul g)"
  have A: "?A\<in>ramified_operator_algebra l" by (rule ramified_derivative_power_coeff_carrier)
  have B: "laurent_comp ?A (ramified_derivative l ^^ m)\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_comp[OF A ramified_derivative_power_carrier])
  have shape: "laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)=
    laurent_comp (ramified_coeff_mul f) (laurent_comp ?A (ramified_derivative l ^^ m))"
    by (simp only: ramified_pbw_atom_def laurent_comp_assoc)
  show ?thesis
    by (simp only: shape ramified_pbw_coeffs_coeff_left[OF assms B, unfolded ramified_coeff_gen_def]
    ramified_pbw_coeffs_right_shift[OF assms A] ramified_coeff_left_linear_apply
    ramified_pbw_right_shift_apply ramified_pbw_coeffs_derivative_pow_coeff[OF assms])
qed

lemma ramified_pbw_coeffs_atom_product_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc j)) (ramified_pbw_atom l g (Suc k)))) (j+k+1)=
    f*laurent_smult (of_nat (Suc j)) (ramified_derivative l g)"
proof -
  have index: "j+k+1=j+Suc k" by presburger
  show ?thesis by (simp only: index ramified_pbw_coeffs_atom_product_all[OF assms]
    ramified_derivative_pbw_power_next)
qed

lemmas ramified_pbw_coeffs_sub = ramified_pbw_coeffs_diff

lemma ramified_pbw_coeffs_atom_commutator_top_zero:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)-
     laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) (n+m)=0"
proof -
  have first: "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) (n+m)=f*g"
    by (simp only: ramified_pbw_coeffs_atom_product_all[OF assms] ramified_derivative_pbw_power_top)
  have index: "n+m=m+n" by simp
  have second: "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) (n+m)=g*f"
    by (subst index)
       (simp only: ramified_pbw_coeffs_atom_product_all[OF assms] ramified_derivative_pbw_power_top)
  show ?thesis by (simp only: ramified_pbw_coeffs_sub[OF assms
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]]
    Poly_Mapping.lookup_minus first second) (simp add: mult.commute)
qed

lemma ramified_pbw_coeffs_atom_commutator_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc j)) (ramified_pbw_atom l g (Suc k))-
     laurent_comp (ramified_pbw_atom l g (Suc k)) (ramified_pbw_atom l f (Suc j)))) (j+k+1)=
    f*laurent_smult (of_nat (Suc j)) (ramified_derivative l g)-
    g*laurent_smult (of_nat (Suc k)) (ramified_derivative l f)"
proof -
  have first: "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc j)) (ramified_pbw_atom l g (Suc k)))) (j+k+1)=
    f*laurent_smult (of_nat (Suc j)) (ramified_derivative l g)"
    by (rule ramified_pbw_coeffs_atom_product_next[OF assms])
  have index: "j+k+1=k+j+1" by simp
  have second: "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l g (Suc k)) (ramified_pbw_atom l f (Suc j)))) (j+k+1)=
    g*laurent_smult (of_nat (Suc k)) (ramified_derivative l f)"
    by (subst index) (rule ramified_pbw_coeffs_atom_product_next[OF assms])
  show ?thesis by (simp only: ramified_pbw_coeffs_sub[OF assms
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]]
    Poly_Mapping.lookup_minus first second)
qed

lemma ramified_pbw_coeffs_monomial_commutator_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l (laurent_T i) (Suc j)) (ramified_pbw_atom l (laurent_T u) (Suc k))-
     laurent_comp (ramified_pbw_atom l (laurent_T u) (Suc k)) (ramified_pbw_atom l (laurent_T i) (Suc j)))) (j+k+1)=
    laurent_smult ((of_nat (Suc j)*of_int u-of_nat (Suc k)*of_int i)/of_nat l::complex)
      (laurent_T (i+u-int l))"
  by (subst ramified_pbw_coeffs_atom_commutator_next[OF assms]; simp only: ramified_derivative_T;
      rule poly_mapping_eqI)
     (simp add: ramified_derivative_T laurent_T_def laurent_smult_single Poly_Mapping.mult_single
       Poly_Mapping.lookup_minus Poly_Mapping.lookup_single when_def algebra_simps diff_divide_distrib)

section \<open>Ramified PBW Reconstruction\<close>

lemma ramified_pbw_reconstruct:
  assumes "0<l" "T\<in>ramified_operator_algebra l"
  shows "(\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l T) j) j)=T"
  using ramified_pbw_coeffs_eval[OF assms]
  by (simp only: ramified_normal_eval_def ramified_pbw_atom_def)

lemma laurent_comp_finite_double_sum:
  assumes "finite S" "finite U" "\<And>j. j\<in>S \<Longrightarrow> laurent_linear (A j)"
  shows "laurent_comp (\<Sum>j\<in>S. A j) (\<Sum>k\<in>U. B k)=
    (\<Sum>j\<in>S. \<Sum>k\<in>U. laurent_comp (A j) (B k))"
  by (simp only: laurent_comp_sum_left[OF assms(1)]; rule sum.cong[OF refl])
     (use assms(2,3) in \<open>auto intro: laurent_comp_sum_right\<close>)

lemma laurent_commutator_finite_double_sum:
  assumes "finite S" "finite U"
    "\<And>j. j\<in>S \<Longrightarrow> laurent_linear (A j)"
    "\<And>k. k\<in>U \<Longrightarrow> laurent_linear (B k)"
  shows "laurent_comp (\<Sum>j\<in>S. A j) (\<Sum>k\<in>U. B k)-
    laurent_comp (\<Sum>k\<in>U. B k) (\<Sum>j\<in>S. A j)=
    (\<Sum>j\<in>S. \<Sum>k\<in>U. laurent_comp (A j) (B k)-laurent_comp (B k) (A j))"
proof -
  have forward: "laurent_comp (\<Sum>j\<in>S. A j) (\<Sum>k\<in>U. B k)=
    (\<Sum>j\<in>S. \<Sum>k\<in>U. laurent_comp (A j) (B k))"
    by (rule laurent_comp_finite_double_sum[OF assms(1,2,3)])
  have backward: "laurent_comp (\<Sum>k\<in>U. B k) (\<Sum>j\<in>S. A j)=
    (\<Sum>j\<in>S. \<Sum>k\<in>U. laurent_comp (B k) (A j))"
    by (simp only: laurent_comp_finite_double_sum[OF assms(2,1,4)]) (rule sum.swap)
  show ?thesis by (simp only: forward backward sum_subtractf)
qed

lemma ramified_pbw_commutator_double_sum:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
  shows "laurent_comp P Q-laurent_comp Q P=
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
      \<Sum>k\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
       laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k)-
       laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j))"
proof -
  let ?A = "\<lambda>j. ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j"
  let ?B = "\<lambda>k. ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k"
  have identity: "laurent_comp (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P). ?A j)
      (\<Sum>k\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q). ?B k)-
    laurent_comp (\<Sum>k\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q). ?B k)
      (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P). ?A j)=
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>k\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      laurent_comp (?A j) (?B k)-laurent_comp (?B k) (?A j))"
    by (intro laurent_commutator_finite_double_sum Poly_Mapping.finite_keys
      ramified_operator_algebra_linear[where l=l] ramified_pbw_atom_carrier)
  show ?thesis using identity by (simp only: ramified_pbw_reconstruct[OF assms(1,2)]
    ramified_pbw_reconstruct[OF assms(1,3)])
qed

lemma ramified_algebra_finset_sum:
  assumes "finite S" "\<And>j. j\<in>S \<Longrightarrow> F j\<in>ramified_operator_algebra l"
  shows "sum F S\<in>ramified_operator_algebra l"
  using assms by (induction S rule: finite_induct)
    (auto simp: ramified_operator_algebra_def intro: laurent_adjoin_zero laurent_adjoin.add)

lemma ramified_pbw_coeffs_finset_sum:
  assumes "0<l" "finite S" "\<And>j. j\<in>S \<Longrightarrow> F j\<in>ramified_operator_algebra l"
  shows "ramified_pbw_coeffs l (sum F S)=(\<Sum>j\<in>S. ramified_pbw_coeffs l (F j))"
proof -
  have eval: "ramified_normal_eval l (\<Sum>j\<in>S. ramified_pbw_coeffs l (F j))=sum F S"
  proof -
    have expanded: "ramified_normal_eval l (\<Sum>j\<in>S. ramified_pbw_coeffs l (F j))=
      (\<Sum>j\<in>S. ramified_normal_eval l (ramified_pbw_coeffs l (F j)))"
      by (rule ramified_normal_eval_sum[OF assms(2)])
    show ?thesis unfolding expanded by (rule sum.cong[OF refl])
      (intro ramified_pbw_coeffs_eval[OF assms(1)] assms(3); assumption)
  qed
  show ?thesis by (rule ramified_pbw_coeffs_eq_of_eval[OF assms(1)
    ramified_algebra_finset_sum[OF assms(2,3)] eval])
qed

lemma ramified_pbw_coeffs_double_sum:
  assumes "0<l" "finite S" "finite U"
    "\<And>j k. j\<in>S \<Longrightarrow> k\<in>U \<Longrightarrow> F j k\<in>ramified_operator_algebra l"
  shows "ramified_pbw_coeffs l (\<Sum>j\<in>S. \<Sum>k\<in>U. F j k)=
    (\<Sum>j\<in>S. \<Sum>k\<in>U. ramified_pbw_coeffs l (F j k))"
proof -
  have inner: "\<And>j. j\<in>S \<Longrightarrow> (\<Sum>k\<in>U. F j k)\<in>ramified_operator_algebra l"
    by (intro ramified_algebra_finset_sum[OF assms(3)] assms(4)) assumption+
  show ?thesis by (simp only: ramified_pbw_coeffs_finset_sum[OF assms(1,2) inner];
    rule sum.cong[OF refl]; intro ramified_pbw_coeffs_finset_sum[OF assms(1,3)] assms(4); assumption+)
qed

lemma ramified_pbw_coeffs_commutator_double_sum:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l (laurent_comp P Q-laurent_comp Q P)) m=
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>k\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      Poly_Mapping.lookup (ramified_pbw_coeffs l
       (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k)-
        laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j))) m)"
proof -
  have data: "ramified_pbw_coeffs l (laurent_comp P Q-laurent_comp Q P)=
    (\<Sum>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>k\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      ramified_pbw_coeffs l
       (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k)-
        laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) k) k)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) j)))"
    by (subst ramified_pbw_commutator_double_sum[OF assms])
       (intro ramified_pbw_coeffs_double_sum[OF assms(1)] Poly_Mapping.finite_keys
        ramified_algebra_diff ramified_algebra_comp ramified_pbw_atom_carrier)
  show ?thesis using arg_cong[OF data, where f="\<lambda>a. Poly_Mapping.lookup a m"]
    by (simp only: Poly_Mapping.lookup_sum)
qed

section \<open>Ramified First Coefficient All\<close>

lemma ramified_pbw_coeffs_right_shift_zero_below:
  assumes "0<l" "T\<in>ramified_operator_algebra l" "j<m"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l (laurent_comp T (ramified_derivative l ^^ m))) j=0"
  by (simp only: ramified_pbw_coeffs_right_shift[OF assms(1,2)] ramified_pbw_right_shift_lookup
    assms(3) if_True)

lemma ramified_pbw_coeffs_atom_product_zero_above:
  assumes "0<l" "n+m<j"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) j=0"
proof (cases "j<m")
  case True
  have shape: "laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)=
    laurent_comp (laurent_comp (ramified_pbw_atom l f n) (ramified_coeff_mul g)) (ramified_derivative l ^^ m)"
    by (simp only: ramified_pbw_atom_def laurent_comp_assoc)
  show ?thesis unfolding shape by (rule ramified_pbw_coeffs_right_shift_zero_below[OF assms(1)
    ramified_algebra_comp[OF ramified_pbw_atom_carrier coeff_mem_ramified_operator_algebra] True])
next
  case False
  have index: "j=(j-m)+m" using False by presburger
  have order: "n<j-m" using assms(2) False by presburger
  show ?thesis by (subst index)
    (simp only: ramified_pbw_coeffs_atom_product_all[OF assms(1)]
      ramified_derivative_pbw_power_zero_above[OF order] mult_zero_right)
qed

lemma ramified_pbw_coeffs_atom_commutator_zero_at_or_above:
  assumes "0<l" "n+m\<le>j"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)-
     laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) j=0"
proof (cases "n+m=j")
  case True
  then show ?thesis
    using ramified_pbw_coeffs_atom_commutator_top_zero[OF assms(1), of f n g m] by simp
next
  case False
  have orders: "n+m<j" "m+n<j" using assms(2) False by presburger+
  show ?thesis by (simp only: ramified_pbw_coeffs_sub[OF assms(1)
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]]
    Poly_Mapping.lookup_minus ramified_pbw_coeffs_atom_product_zero_above[OF assms(1) orders(1)]
    ramified_pbw_coeffs_atom_product_zero_above[OF assms(1) orders(2)] diff_self)
qed

lemma ramified_pbw_key_order_bound:
  "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow> n\<le>ramified_pbw_order l P"
  unfolding ramified_pbw_order_def by (intro Max_ge) auto

lemma ramified_pbw_coeffs_commutator_zero_at_or_above_orders:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "ramified_pbw_order l P+ramified_pbw_order l Q\<le>j"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l (laurent_comp P Q-laurent_comp Q P)) j=0"
unfolding ramified_pbw_coeffs_commutator_double_sum[OF assms(1,2,3)]
proof (intro sum.neutral ballI)
  fix n m assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
  have "n+m\<le>j" using ramified_pbw_key_order_bound[OF n] ramified_pbw_key_order_bound[OF m]
    assms(4) by arith
  then show "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n)
      (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)-
     laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)
      (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n))) j=0"
    by (rule ramified_pbw_coeffs_atom_commutator_zero_at_or_above[OF assms(1)])
qed

lemma ramified_pbw_atom_zero:
  "ramified_pbw_atom l f 0=ramified_coeff_mul f"
  by (simp only: ramified_pbw_atom_def funpow.simps(1) laurent_comp_id)

lemma ramified_pbw_coeffs_coeff_atom:
  assumes "0<l"
  shows "ramified_pbw_coeffs l (ramified_pbw_atom l f n)=ramified_pbw_right_shift (Poly_Mapping.single 0 f) n"
  by (rule ramified_pbw_coeffs_eq_of_eval[OF assms ramified_pbw_atom_carrier])
    (simp only: ramified_normal_eval_right_shift ramified_normal_eval_single funpow.simps(1)
      laurent_comp_id ramified_pbw_atom_def)

lemma ramified_pbw_right_shift_single_zero_below:
  "j<n \<Longrightarrow> Poly_Mapping.lookup (ramified_pbw_right_shift (Poly_Mapping.single 0 f) n) j=0"
  by (simp only: ramified_pbw_right_shift_lookup if_True)

lemma ramified_pbw_coeffs_coeff_atom_zero_below:
  "0<l \<Longrightarrow> j<n \<Longrightarrow> Poly_Mapping.lookup (ramified_pbw_coeffs l (ramified_pbw_atom l f n)) j=0"
  by (simp only: ramified_pbw_coeffs_coeff_atom ramified_pbw_right_shift_single_zero_below)

lemma ramified_pbw_coeffs_positive_zero_product_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc n)) (ramified_pbw_atom l g 0))) n=
    f*laurent_smult (of_nat (Suc n)) (ramified_derivative l g)"
  using ramified_pbw_coeffs_atom_product_all[OF assms, where f=f and g=g and n="Suc n" and m=0 and r=n]
  by (simp only: add_0_right ramified_derivative_pbw_power_next)

lemma ramified_pbw_coeffs_zero_positive_product_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l g 0) (ramified_pbw_atom l f (Suc n)))) n=0"
  by (simp only: ramified_pbw_atom_zero
    ramified_pbw_coeffs_coeff_left[OF assms ramified_pbw_atom_carrier, unfolded ramified_coeff_gen_def]
    ramified_coeff_left_linear_apply ramified_pbw_coeffs_coeff_atom_zero_below[OF assms lessI]
    mult_zero_right)

lemma ramified_pbw_coeffs_positive_zero_commutator_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc n)) (ramified_pbw_atom l g 0)-
     laurent_comp (ramified_pbw_atom l g 0) (ramified_pbw_atom l f (Suc n)))) n=
    f*laurent_smult (of_nat (Suc n)) (ramified_derivative l g)"
  by (simp only: ramified_pbw_coeffs_sub[OF assms
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]]
    Poly_Mapping.lookup_minus ramified_pbw_coeffs_positive_zero_product_next[OF assms]
    ramified_pbw_coeffs_zero_positive_product_next[OF assms] diff_zero)

lemma laurent_smult_zero_scalar:
  "laurent_smult 0 f=0"
  by (rule poly_mapping_eqI) (simp add: laurent_smult_lookup)

lemma ramified_pbw_coeffs_atom_commutator_first_any_second:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc n)) (ramified_pbw_atom l g m)-
     laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f (Suc n)))) (n+m)=
    f*laurent_smult (of_nat (Suc n)) (ramified_derivative l g)-
    g*laurent_smult (of_nat m) (ramified_derivative l f)"
proof (cases m)
  case 0
  show ?thesis by (simp only: 0 add_0_right of_nat_0 laurent_smult_zero_scalar
    mult_zero_right diff_zero ramified_pbw_coeffs_positive_zero_commutator_next[OF assms])
next
  case (Suc k)
  have index: "n+Suc k=n+k+1" by presburger
  show ?thesis by (simp only: Suc index ramified_pbw_coeffs_atom_commutator_next[OF assms])
qed

lemma ramified_pbw_coeffs_atom_commutator_first_extremal:
  assumes "0<l" "laurent_upper f i" "laurent_upper g u"
    "i\<in>Poly_Mapping.keys f" "u\<in>Poly_Mapping.keys g"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f (Suc n)) (ramified_pbw_atom l g m)-
     laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f (Suc n)))) (n+m)) (i+u-int l)=
    ((of_nat (Suc n)*of_int u-of_nat m*of_int i)/of_nat l::complex)*
    Poly_Mapping.lookup f i*Poly_Mapping.lookup g u"
  by (simp only: ramified_pbw_coeffs_atom_commutator_first_any_second[OF assms(1)]
    ramified_first_contraction_extremal_coeff[OF assms(2,3,4,5)])

lemma ramified_pbw_coeffs_positive_zero_monomial_next:
  assumes "0<l"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l (laurent_T i) (Suc j)) (ramified_pbw_atom l (laurent_T u) 0)-
     laurent_comp (ramified_pbw_atom l (laurent_T u) 0) (ramified_pbw_atom l (laurent_T i) (Suc j)))) j=
    laurent_smult ((of_nat (Suc j)*of_int u)/of_nat l::complex) (laurent_T (i+u-int l))"
  by (subst ramified_pbw_coeffs_positive_zero_commutator_next[OF assms];
      simp only: ramified_derivative_T; rule poly_mapping_eqI)
     (simp add: laurent_T_def laurent_smult_single Poly_Mapping.mult_single
       Poly_Mapping.lookup_single when_def algebra_simps)

lemma ramified_coeff_gen_commute:
  "laurent_comp (ramified_coeff_mul f) (ramified_coeff_mul g)-
   laurent_comp (ramified_coeff_mul g) (ramified_coeff_mul f)=0"
  by (rule ext) (simp add: laurent_comp_def ramified_coeff_mul_def mult.left_commute)

section \<open>Ramified Contraction Weight All\<close>

lemma ramified_pbw_coeffs_atom_product_upper:
  assumes "0<l" "laurent_upper f B" "laurent_upper g C"
  shows "laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) (r+m))
    (B+C-int l*(int n-int r))"
proof -
  have bound: "laurent_upper (f*Poly_Mapping.lookup (ramified_derivative_pbw_power l g n) r)
    (B+(C-int l*(int n-int r)))"
    by (rule laurent_upper_mul[OF assms(2) ramified_derivative_pbw_power_upper[OF assms(3)]])
  show ?thesis using bound by (simp only: ramified_pbw_coeffs_atom_product_all[OF assms(1)];
    simp add: algebra_simps)
qed

lemma ramified_pbw_coeffs_atom_product_weight_upper:
  assumes "0<l" "0<rho" "laurent_upper f B" "laurent_upper g C"
    "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) (r+m))"
  shows "ramified_weight l rho sigma (v,r+m)\<le>
    rho*(B+C)+int l*sigma*(int n+int m)-int l*(rho+sigma)*(int n-int r)"
proof -
  have bound: "v\<le>B+C-int l*(int n-int r)"
    using ramified_pbw_coeffs_atom_product_upper[OF assms(1,3,4), where n=n and m=m and r=r]
      assms(5)
    by (auto simp: laurent_upper_def)
  have scaled: "rho*v\<le>rho*(B+C-int l*(int n-int r))"
    by (rule mult_left_mono[OF bound]) (use assms(2) in arith)
  show ?thesis using scaled by (simp add: ramified_weight_def algebra_simps)
qed

lemma ramified_pbw_coeffs_atom_product_below_first_of_defect:
  assumes "0<l" "0<rho" "0<rho+sigma" "laurent_upper f B" "laurent_upper g C"
    "r+1\<le>n" "rho*B+int l*sigma*int n\<le>A" "rho*C+int l*sigma*int m\<le>D"
    "rho*B+int l*sigma*int n<A \<or> rho*C+int l*sigma*int m<D \<or> r+2\<le>n"
    "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) (r+m))"
  shows "ramified_weight l rho sigma (v,r+m)<A+D-int l*(rho+sigma)"
proof -
  let ?s = "int l*(rho+sigma)"
  let ?p = "rho*B+int l*sigma*int n"
  let ?q = "rho*C+int l*sigma*int m"
  have positive: "0<?s" using assms(1,3) by (intro mult_pos_pos) simp_all
  have gap: "1\<le>int n-int r" using assms(6) by presburger
  have step: "?s\<le>?s*(int n-int r)"
    using mult_left_mono[OF gap, of ?s] positive by simp
  have weight: "ramified_weight l rho sigma (v,r+m)\<le>?p+?q-?s*(int n-int r)"
    using ramified_pbw_coeffs_atom_product_weight_upper[OF assms(1,2,4,5,10), where sigma=sigma]
    by (simp add: algebra_simps)
  consider "?p<A" | "?q<D" | "r+2\<le>n" using assms(9) by blast
  then show ?thesis
  proof cases
    case 1 show ?thesis using weight step 1 assms(8) by arith
  next
    case 2 show ?thesis using weight step 2 assms(7) by arith
  next
    case 3
    have gap2: "2\<le>int n-int r" using 3 by presburger
    have step2: "?s*2\<le>?s*(int n-int r)"
      by (rule mult_left_mono[OF gap2]) (use positive in arith)
    show ?thesis using weight step2 positive assms(7,8) by arith
  qed
qed

lemma ramified_monomial_higher_contraction_below_first:
  assumes "0<l" "0<rho" "0<rho+sigma" "j+2\<le>n"
    "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_derivative_pbw_power l (laurent_T u) n) j)"
  shows "ramified_weight l rho sigma (i+v,j+k)<
    ramified_weight l rho sigma (i+u,n+k)-int l*(rho+sigma)"
proof -
  have bound: "v\<le>u-int l*(int n-int j)"
    by (rule ramified_derivative_pbw_power_monomial_exponent_upper[OF assms(5)])
  have scaled: "rho*v\<le>rho*(u-int l*(int n-int j))"
    by (rule mult_left_mono[OF bound]) (use assms(2) in arith)
  have weight: "ramified_weight l rho sigma (i+v,j+k)\<le>
    ramified_weight l rho sigma (i+u,n+k)-int l*(rho+sigma)*(int n-int j)"
    using scaled by (simp add: ramified_weight_def algebra_simps)
  have positive: "0<int l*(rho+sigma)" using assms(1,3) by (intro mult_pos_pos) simp_all
  have gap: "2\<le>int n-int j" using assms(4) by presburger
  have step: "int l*(rho+sigma)*2\<le>int l*(rho+sigma)*(int n-int j)"
    by (rule mult_left_mono[OF gap]) (use positive in arith)
  show ?thesis using weight positive step by arith
qed

section \<open>Ramified Product Weight All\<close>

lemma ramified_pbw_coeffs_atom_product_support_order:
  assumes "0<l" "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) j\<noteq>0"
  shows "m\<le>j \<and> j\<le>n+m"
proof -
  have lower: "m\<le>j"
  proof (rule ccontr)
    assume "\<not>m\<le>j" then have below: "j<m" by arith
    have shape: "laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)=
      laurent_comp (laurent_comp (ramified_pbw_atom l f n) (ramified_coeff_mul g)) (ramified_derivative l ^^ m)"
      by (simp only: ramified_pbw_atom_def laurent_comp_assoc)
    have zero: "Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) j=0"
      unfolding shape by (rule ramified_pbw_coeffs_right_shift_zero_below[OF assms(1)
        ramified_algebra_comp[OF ramified_pbw_atom_carrier coeff_mem_ramified_operator_algebra] below])
    show False using zero assms(2) by contradiction
  qed
  have upper: "j\<le>n+m"
    using ramified_pbw_coeffs_atom_product_zero_above[OF assms(1), where n=n and m=m and j=j and f=f and g=g]
      assms(2) by (cases "n+m<j") auto
  show ?thesis using lower upper by simp
qed

lemma ramified_pbw_coeffs_atom_product_weight_upper_all:
  assumes "0<l" "0<rho" "laurent_upper f B" "laurent_upper g C"
    "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) j)"
  shows "ramified_weight l rho sigma (v,j)\<le>
    rho*(B+C)+int l*sigma*(int n+int m)-int l*(rho+sigma)*(int n+int m-int j)"
proof -
  have nonzero: "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) j\<noteq>0"
    using assms(5) by auto
  have lower: "m\<le>j"
    using ramified_pbw_coeffs_atom_product_support_order[OF assms(1) nonzero] by simp
  have index: "j=(j-m)+m" using lower by presburger
  have cast: "int (j-m)=int j-int m" using lower by presburger
  have support: "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) ((j-m)+m))"
    using assms(5) index by simp
  note bound = ramified_pbw_coeffs_atom_product_weight_upper[OF assms(1,2,3,4) support, where sigma=sigma]
  show ?thesis using bound by (simp only: index[symmetric] cast; simp add: algebra_simps)
qed

lemma ramified_pbw_coeffs_atom_commutator_weight_upper_all:
  assumes "0<l" "0<rho" "laurent_upper f B" "laurent_upper g C"
    "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)-
       laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) j)"
  shows "ramified_weight l rho sigma (v,j)\<le>
    rho*(B+C)+int l*sigma*(int n+int m)-int l*(rho+sigma)*(int n+int m-int j)"
proof -
  let ?U = "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m))) j"
  let ?V = "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) j"
  have either: "v\<in>Poly_Mapping.keys ?U \<or> v\<in>Poly_Mapping.keys ?V"
    using assms(5) by (auto simp: ramified_pbw_coeffs_sub[OF assms(1)
      ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]
      ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]]
      Poly_Mapping.lookup_minus Poly_Mapping.in_keys_iff)
  then show ?thesis
  proof
    assume "v\<in>Poly_Mapping.keys ?U"
    then show ?thesis by (rule ramified_pbw_coeffs_atom_product_weight_upper_all[OF assms(1,2,3,4)])
  next
    assume supported: "v\<in>Poly_Mapping.keys ?V"
    show ?thesis
      using ramified_pbw_coeffs_atom_product_weight_upper_all[OF assms(1,2,4,3) supported, where sigma=sigma]
      by (simp add: algebra_simps)
  qed
qed

lemma ramified_pbw_coeffs_atom_commutator_below_first_of_defect_all:
  assumes "0<l" "0<rho" "0<rho+sigma" "laurent_upper f B" "laurent_upper g C"
    "j+1\<le>n+m" "rho*B+int l*sigma*int n\<le>A" "rho*C+int l*sigma*int m\<le>D"
    "rho*B+int l*sigma*int n<A \<or> rho*C+int l*sigma*int m<D \<or> j+2\<le>n+m"
    "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)-
       laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) j)"
  shows "ramified_weight l rho sigma (v,j)<A+D-int l*(rho+sigma)"
proof -
  let ?s = "int l*(rho+sigma)"
  let ?p = "rho*B+int l*sigma*int n"
  let ?q = "rho*C+int l*sigma*int m"
  have positive: "0<?s" using assms(1,3) by (intro mult_pos_pos) simp_all
  have gap: "1\<le>int n+int m-int j" using assms(6) by presburger
  have step: "?s\<le>?s*(int n+int m-int j)"
    using mult_left_mono[OF gap, of ?s] positive by simp
  have weight: "ramified_weight l rho sigma (v,j)\<le>?p+?q-?s*(int n+int m-int j)"
    using ramified_pbw_coeffs_atom_commutator_weight_upper_all[OF assms(1,2,4,5,10), where sigma=sigma]
    by (simp add: algebra_simps)
  consider "?p<A" | "?q<D" | "j+2\<le>n+m" using assms(9) by blast
  then show ?thesis
  proof cases
    case 1 show ?thesis using weight step 1 assms(8) by arith
  next
    case 2 show ?thesis using weight step 2 assms(7) by arith
  next
    case 3
    have gap2: "2\<le>int n+int m-int j" using 3 by presburger
    have step2: "?s*2\<le>?s*(int n+int m-int j)"
      by (rule mult_left_mono[OF gap2]) (use positive in arith)
    show ?thesis using weight step2 positive assms(7,8) by arith
  qed
qed

section \<open>Ramified Full Weight Filter\<close>

lemma ramified_pbw_coeffs_commutator_weight_defect_zero:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
      laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (B n)"
    "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
      laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (C m)"
    "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
      rho*B n+int l*sigma*int n\<le>A"
    "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
      rho*C m+int l*sigma*int m\<le>D"
    "\<And>n m. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
      m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow> j+1\<le>n+m \<Longrightarrow>
      rho*B n+int l*sigma*int n<A \<or> rho*C m+int l*sigma*int m<D \<or> j+2\<le>n+m"
    "A+D-int l*(rho+sigma)\<le>ramified_weight l rho sigma (v,j)"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=0"
proof -
  have zero: "Poly_Mapping.lookup
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      Poly_Mapping.lookup (ramified_pbw_coeffs l
       (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)-
        laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n))) j) v=0"
  proof (rule ramified_weight_double_sum_coeff_zero[OF Poly_Mapping.finite_keys Poly_Mapping.finite_keys assms(2) _ assms(11)])
    fix n m u assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
      and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
      and u: "u\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
       (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)-
        laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)
         (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n))) j)"
    have contraction: "j+1\<le>n+m"
    proof (rule ccontr)
      assume "\<not>j+1\<le>n+m" then have top: "n+m\<le>j" by presburger
      note zero = ramified_pbw_coeffs_atom_commutator_zero_at_or_above[OF assms(1) top,
        where f="Poly_Mapping.lookup (ramified_pbw_coeffs l P) n" and g="Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m"]
      show False using u zero by simp
    qed
    show "ramified_weight l rho sigma (u,j)<A+D-int l*(rho+sigma)"
      by (rule ramified_pbw_coeffs_atom_commutator_below_first_of_defect_all[OF assms(1,2,3)
        assms(6)[OF n] assms(7)[OF m] contraction assms(8)[OF n] assms(9)[OF m]
        assms(10)[OF n m contraction] u])
  qed
  show ?thesis using zero by (simp only: ramified_pbw_coeffs_commutator_double_sum[OF assms(1,4,5)])
qed

lemma ramified_pbw_coeffs_commutator_first_weight_survivor:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
      laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (B n)"
    "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
      laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (C m)"
    "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
      rho*B n+int l*sigma*int n\<le>A"
    "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
      rho*C m+int l*sigma*int m\<le>D"
    "A+D-int l*(rho+sigma)\<le>ramified_weight l rho sigma (v,j)"
    "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp P Q-laurent_comp Q P)) j) v\<noteq>0"
  shows "\<exists>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
    \<exists>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      j+1=n+m \<and> rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D"
proof (rule ccontr)
  assume none: "\<not>(\<exists>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
    \<exists>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      j+1=n+m \<and> rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D)"
  have defect: "\<And>n m. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
    m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow> j+1\<le>n+m \<Longrightarrow>
    rho*B n+int l*sigma*int n<A \<or> rho*C m+int l*sigma*int m<D \<or> j+2\<le>n+m"
  proof -
    fix n m assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
      and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)" and count: "j+1\<le>n+m"
    have missing: "\<not>(j+1=n+m \<and> rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D)"
      using none n m by blast
    show "rho*B n+int l*sigma*int n<A \<or> rho*C m+int l*sigma*int m<D \<or> j+2\<le>n+m"
      using missing assms(8)[OF n] assms(9)[OF m] count by presburger
  qed
  show False
    using assms(11)
      ramified_pbw_coeffs_commutator_weight_defect_zero[OF assms(1,2,3,4,5,6,7,8,9) defect assms(10)]
    by contradiction
qed

end
