theory GGV_Companion_Theory
  imports Weyl_Symbol_Contractions Fourier_Weyl_Automorphism Bivariate_Multiplicity_Ratios
    Poisson_Bracket_Structure One_Sided_Global_Affine Weight_Filtration_Joseph
begin

hide_const (open) Fourier_Weyl_Automorphism.Q

text \<open>Global face power ratios, leading powers, mate descent, proper-power descent, GGV
Joseph and companion inputs, and case-field adapters.\<close>

section \<open>GGV Inputs\<close>

text \<open>The source Prop-valued structure has no data fields. Its exact
native semantics is the conjunction of its six universally quantified
propositions; no structural field is registered as an axiom.\<close>

definition GGVGradesInput::bool where
 "GGVGradesInput \<longleftrightarrow> (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<exists>e\<in>biv_support(pbw_symbol P). 0<pair_grade e) \<and> (\<exists>e\<in>biv_support(pbw_symbol P). pair_grade e<0))"

definition GGVCompanionInput::bool where
 "GGVCompanionInput \<longleftrightarrow> (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R F::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 weighted_homogeneous rho sigma (rho+sigma) F \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k \<and> biv_poisson R F=R)))"

definition GGVCaseSplitInput::bool where
 "GGVCaseSplitInput \<longleftrightarrow> (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 case_alternative P \<or> case_alternative(fourier_alg_hom P))"

definition GGVDegreeBoundInput::bool where
 "GGVDegreeBoundInput \<longleftrightarrow> (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 15<gcd(total_degree P)(total_degree Q))"

definition GGVCutCornerInput::bool where
 "GGVCutCornerInput \<longleftrightarrow> (\<forall>P Q::complex poly_operator. \<forall>rho sigma::int. \<forall>u v n d h::nat.
 is_counterexample_pair P Q \<longrightarrow> is_direction rho sigma \<longrightarrow> 0<rho \<longrightarrow> sigma\<le>0 \<longrightarrow>
 in_direction rho sigma P \<longrightarrow> in_direction rho sigma Q \<longrightarrow>
 0<v_degree rho sigma P \<longrightarrow> 0<v_degree rho sigma Q \<longrightarrow>
 rho+sigma<v_degree rho sigma P+v_degree rho sigma Q \<longrightarrow>
 \<not>v_degree rho sigma P dvd v_degree rho sigma Q \<longrightarrow> \<not>v_degree rho sigma Q dvd v_degree rho sigma P \<longrightarrow>
 (\<exists>e\<in>biv_support(leading_form rho sigma P). pair_grade e<0) \<longrightarrow>
 (\<exists>e\<in>biv_support(leading_form rho sigma Q). pair_grade e<0) \<longrightarrow>
 (u,v)\<in>biv_support(leading_form rho sigma P) \<longrightarrow>
 (\<forall>e\<in>biv_support(leading_form rho sigma P). pair_grade e\<le>pair_grade(u,v)) \<longrightarrow>
 v_degree rho sigma Q*int d=v_degree rho sigma P*int n \<longrightarrow>
 1<n \<longrightarrow> 1<d \<longrightarrow> coprime n d \<longrightarrow> 2\<le>h \<longrightarrow>
 \<not>(((of_nat u+((of_nat v::rat)-of_nat(max_root_mult(cut_poly rho sigma P)))*of_int sigma/of_int rho)/of_nat d=
 of_nat h-1/of_int rho) \<and> (of_nat(max_root_mult(cut_poly rho sigma P))::rat)/of_nat d=of_nat h))"

definition GGVPolynomialCornerInput::bool where
 "GGVPolynomialCornerInput \<longleftrightarrow> (\<forall>P Q::complex poly_operator. \<forall>rho sigma::int. \<forall>a b n d h::nat.
 is_counterexample_pair P Q \<longrightarrow> is_direction rho sigma \<longrightarrow> sigma\<le>0 \<longrightarrow>
 in_direction rho sigma P \<longrightarrow> in_direction rho sigma Q \<longrightarrow>
 0<v_degree rho sigma P \<longrightarrow> 0<v_degree rho sigma Q \<longrightarrow>
 \<not>v_degree rho sigma P dvd v_degree rho sigma Q \<longrightarrow> \<not>v_degree rho sigma Q dvd v_degree rho sigma P \<longrightarrow>
 (a,b)\<in>biv_support(leading_form rho sigma P) \<longrightarrow>
 (\<forall>e\<in>biv_support(leading_form rho sigma P). pair_grade(a,b)\<le>pair_grade e) \<longrightarrow>
 v_degree rho sigma Q*int d=v_degree rho sigma P*int n \<longrightarrow>
 1<n \<longrightarrow> 1<d \<longrightarrow> coprime n d \<longrightarrow> 2\<le>h \<longrightarrow>
 \<not>((of_nat a::rat)/of_nat d=of_nat h-1 \<and> (of_nat b::rat)/of_nat d=of_nat h))"

definition GGVInputs::bool where
 "GGVInputs \<longleftrightarrow> GGVGradesInput \<and> GGVCompanionInput \<and> GGVCaseSplitInput \<and>
 GGVDegreeBoundInput \<and> GGVCutCornerInput \<and> GGVPolynomialCornerInput"

lemma GGVInputs_grades_opposite: "GGVInputs \<Longrightarrow> GGVGradesInput"
 by (simp add: GGVInputs_def)
lemma GGVInputs_companion: "GGVInputs \<Longrightarrow> GGVCompanionInput"
 by (simp add: GGVInputs_def)
lemma GGVInputs_caseSplit: "GGVInputs \<Longrightarrow> GGVCaseSplitInput"
 by (simp add: GGVInputs_def)
lemma GGVInputs_degreeBound: "GGVInputs \<Longrightarrow> GGVDegreeBoundInput"
 by (simp add: GGVInputs_def)
lemma GGVInputs_cutCorner: "GGVInputs \<Longrightarrow> GGVCutCornerInput"
 by (simp add: GGVInputs_def)
lemma GGVInputs_corner: "GGVInputs \<Longrightarrow> GGVPolynomialCornerInput"
 by (simp add: GGVInputs_def)

section \<open>Global Face Power Ratio\<close>

lemma global_leading_form_nonzero_of_positive_degree:
 fixes T::"complex poly_operator"
 assumes positive: "0<v_degree rho sigma T"
 shows "leading_form rho sigma T\<noteq>0"
proof -
 have degree: "weighted_degree rho sigma (pbw_symbol T)=bot.Value(v_degree rho sigma T)"
   using positive by (cases "weighted_degree rho sigma (pbw_symbol T)")
     (simp_all add: v_degree_def)
 show ?thesis unfolding leading_form_def by (rule weighted_top_component_nonzero[OF degree])
qed

lemma counterexample_leading_faces_power_ratio:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 shows "\<exists>m omega::nat. \<exists>c::complex. 0<m \<and> 0< omega \<and> c\<noteq>0 \<and>
 int m=v_degree rho sigma P \<and> int omega=v_degree rho sigma Q \<and>
 (leading_form rho sigma Q)^m=[:[:c:]:]*(leading_form rho sigma P)^omega"
proof -
 have Ppos: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have swap: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 have Qpos: "0<v_degree rho sigma Q"
   by (rule counterexample_vDeg_pos_all_directions[OF swap direction])
 let ?m="nat(v_degree rho sigma P)" let ?omega="nat(v_degree rho sigma Q)"
 have m: "0<?m" and omega: "0<?omega" using Ppos Qpos by simp_all
 have mcast: "int ?m=v_degree rho sigma P" and ocast: "int ?omega=v_degree rho sigma Q"
   using Ppos Qpos by simp_all
 have Phom: "weighted_homogeneous rho sigma (int ?m) (leading_form rho sigma P)"
   unfolding mcast leading_form_def by (rule weighted_component_homogeneous)
 have Qhom: "weighted_homogeneous rho sigma (int ?omega) (leading_form rho sigma Q)"
   unfolding ocast leading_form_def by (rule weighted_component_homogeneous)
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF Ppos])
 have Qnz: "leading_form rho sigma Q\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF Qpos])
 have zero: "biv_poisson (leading_form rho sigma Q) (leading_form rho sigma P)=0"
   by (rule counterexample_leadingPoisson_zero_all_directions[OF pair direction])
 obtain c where c: "c\<noteq>0" and power: "(leading_form rho sigma Q)^?m=[:[:c:]:]*(leading_form rho sigma P)^?omega"
   using homogeneous_poisson_power_ratio[OF m omega Qnz Pnz Qhom Phom zero] by auto
 show ?thesis by (intro exI[of _ ?m] exI[of _ ?omega] exI[of _ c])
   (use m omega c mcast ocast power in blast)
qed

lemma counterexample_leading_faces_prime_multiplicity_ratio:
 fixes P Q::"complex poly_operator" and p::"complex bivariate"
 assumes pair: "is_counterexample_pair P Q"
   and direction: "is_direction rho sigma" and prime: "prime_elem p"
 shows "\<exists>m omega::nat. 0<m \<and> 0< omega \<and> int m=v_degree rho sigma P \<and>
 int omega=v_degree rho sigma Q \<and> m*multiplicity p (leading_form rho sigma Q)=
 omega*multiplicity p (leading_form rho sigma P)"
proof -
 obtain m omega c where m: "0<m" and omega: "0< omega" and c: "c\<noteq>0"
 and mc: "int m=v_degree rho sigma P" and oc: "int omega=v_degree rho sigma Q"
 and power: "(leading_form rho sigma Q)^m=[:[:c:]:]*(leading_form rho sigma P)^omega"
   using counterexample_leading_faces_power_ratio[OF pair direction] by auto
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use m mc in simp)
 have Qnz: "leading_form rho sigma Q\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use omega oc in simp)
 have eq:
   "m*multiplicity p (leading_form rho sigma Q)= omega*multiplicity p (leading_form rho sigma P)"
   by (rule multiplicity_power_ratio[OF Qnz Pnz c power prime])
 show ?thesis by (intro exI[of _ m] exI[of _ omega]) (use m omega mc oc eq in blast)
qed

lemma counterexample_leading_faces_common_root_of_coprime_ratio:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and n: "0<n" and d: "0<d" and cop: "coprime d n"
 and ratio: "nat(v_degree rho sigma Q)*d=nat(v_degree rho sigma P)*n"
 shows "\<exists>S nu mu. S\<noteq>0 \<and> nu\<noteq>0 \<and> mu\<noteq>0 \<and>
 leading_form rho sigma P=[:[:nu:]:]*S^d \<and> leading_form rho sigma Q=[:[:mu:]:]*S^n"
proof -
 obtain m omega c where m: "0<m" and omega: "0< omega" and c: "c\<noteq>0"
 and mc: "int m=v_degree rho sigma P" and oc: "int omega=v_degree rho sigma Q"
 and power: "(leading_form rho sigma Q)^m=[:[:c:]:]*(leading_form rho sigma P)^omega"
   using counterexample_leading_faces_power_ratio[OF pair direction] by auto
 have mn: "m=nat(v_degree rho sigma P)" and on: "omega=nat(v_degree rho sigma Q)"
   using mc oc by (metis nat_int)+
 have reduced: "omega*d=m*n" using ratio by (simp only: mn on)
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use m mc in simp)
 have Qnz: "leading_form rho sigma Q\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use omega oc in simp)
 show ?thesis
   by (rule bivariate_common_root_of_coprime_ratio[OF Qnz Pnz c reduced m omega n d cop power])
qed

lemma counterexample_leading_faces_homogeneous_common_root:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and n: "0<n" and d: "0<d" and cop: "coprime d n"
 and ratio: "nat(v_degree rho sigma Q)*d=nat(v_degree rho sigma P)*n"
 shows "\<exists>S nu mu r. S\<noteq>0 \<and> nu\<noteq>0 \<and> mu\<noteq>0 \<and>
 weighted_homogeneous rho sigma r S \<and> v_degree rho sigma P=int d*r \<and>
 leading_form rho sigma P=[:[:nu:]:]*S^d \<and> leading_form rho sigma Q=[:[:mu:]:]*S^n"
proof -
 obtain S nu mu where S: "S\<noteq>0" and nu: "nu\<noteq>0" and mu: "mu\<noteq>0"
 and Pshape: "leading_form rho sigma P=[:[:nu:]:]*S^d"
 and Qshape: "leading_form rho sigma Q=[:[:mu:]:]*S^n"
   using counterexample_leading_faces_common_root_of_coprime_ratio[OF pair direction n d cop ratio]
     by auto
 have support: "biv_support(leading_form rho sigma P)=biv_support(S^d)"
   by (simp add: Pshape biv_support_def biv_coeff_def nu)
 have Phom: "weighted_homogeneous rho sigma (v_degree rho sigma P) (leading_form rho sigma P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have powerhom: "weighted_homogeneous rho sigma (v_degree rho sigma P) (S^d)"
   using Phom support by (simp only: weighted_homogeneous_def)
 obtain r where hom: "weighted_homogeneous rho sigma r S" and weight: "v_degree rho sigma P=int d*r"
   using weighted_homogeneous_root_of_power[OF S d powerhom] by auto
 show ?thesis
   by (intro exI[of _ S] exI[of _ nu] exI[of _ mu] exI[of _ r] conjI;
       fact S nu mu hom weight Pshape Qshape)
qed

lemma global_reduced_face_ratio_positive:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and cop: "coprime d n"
 and ratio: "nat(v_degree rho sigma Q)*d=nat(v_degree rho sigma P)*n"
 shows "0<n \<and> 0<d"
proof -
 have Ppos: "0<nat(v_degree rho sigma P)"
   using counterexample_vDeg_pos_all_directions[OF pair direction] by simp
 have Qpos: "0<nat(v_degree rho sigma Q)"
   using counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction]
     by simp
 have dpos: "0<d"
 proof (rule ccontr)
   assume "\<not>0<d" then have dz: "d=0" by simp
   have nz: "n=0" using ratio Ppos by (simp add: dz)
   show False using cop by (simp add: dz nz)
 qed
 have npos: "0<n"
 proof (rule ccontr)
   assume "\<not>0<n" then have nz: "n=0" by simp
   have dz: "d=0" using ratio Qpos by (simp add: nz)
   show False using cop by (simp add: dz nz)
 qed
 show ?thesis using npos dpos by blast
qed

lemma counterexample_first_leading_face_power_of_coprime_ratio:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and cop: "coprime d n"
 and ratio: "nat(v_degree rho sigma Q)*d=nat(v_degree rho sigma P)*n"
 shows "\<exists>nu S. nu\<noteq>0 \<and> leading_form rho sigma P=[:[:nu:]:]*S^d"
proof -
 have pos: "0<n \<and> 0<d" by (rule global_reduced_face_ratio_positive[OF pair direction cop ratio])
 have npos: "0<n" and dpos: "0<d" using pos by auto
 show ?thesis
   using counterexample_leading_faces_common_root_of_coprime_ratio[OF pair direction npos dpos cop ratio]
     by blast
qed

lemma counterexample_both_leading_faces_powers_of_coprime_ratio:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and cop: "coprime d n"
 and ratio: "nat(v_degree rho sigma Q)*d=nat(v_degree rho sigma P)*n"
 shows "(\<exists>nu S. nu\<noteq>0 \<and> leading_form rho sigma P=[:[:nu:]:]*S^d) \<and>
 (\<exists>mu T. mu\<noteq>0 \<and> leading_form rho sigma Q=[:[:mu:]:]*T^n)"
proof -
 have pos: "0<n \<and> 0<d" by (rule global_reduced_face_ratio_positive[OF pair direction cop ratio])
 have npos: "0<n" and dpos: "0<d" using pos by auto
 show ?thesis
   using counterexample_leading_faces_common_root_of_coprime_ratio[OF pair direction npos dpos cop ratio]
     by blast
qed

section \<open>Leading Powers\<close>

lemma leadingForm_pow_succ:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and sum: "0<rho+sigma"
 and degree: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
 shows "weighted_degree rho sigma (pbw_symbol(P ^^ Suc n))=bot.Value(int(Suc n)*m) \<and>
 leading_form rho sigma (P ^^ Suc n)=(leading_form rho sigma P)^Suc n"
proof (induction n)
 case 0
 then show ?case using degree by simp
next
 case (Suc n)
 have carrier: "(P ^^ Suc n)\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_power) (use P in \<open>simp add: weyl_algebra_def\<close>)
 have power_degree: "weighted_degree rho sigma (pbw_symbol(P ^^ Suc n))=bot.Value(int(Suc n)*m)"
   using Suc.IH by blast
 have power_face: "leading_form rho sigma (P ^^ Suc n)=(leading_form rho sigma P)^Suc n"
   using Suc.IH by blast
 have product:
   "weighted_degree rho sigma (pbw_symbol(op_comp P (P ^^ Suc n)))=bot.Value(m+int(Suc n)*m) \<and>
    leading_form rho sigma (op_comp P (P ^^ Suc n))=leading_form rho sigma P*leading_form rho sigma (P ^^ Suc n)"
   by (rule symbol_mul_degree_and_leading_form[OF P carrier sum degree power_degree])
 have operator_power: "op_comp P (P ^^ Suc n)=P ^^ Suc(Suc n)"
   by (simp add: op_comp_def fun_eq_iff)
 have integer_power: "m+int(Suc n)*m=int(Suc(Suc n))*m"
   by (simp add: algebra_simps)
 show ?case using product by (simp only: operator_power integer_power power_face)
   (simp add: power_Suc mult.commute)
qed

lemma leadingForm_smul:
 fixes P::"complex poly_operator" and c::complex
 assumes P: "P\<in>weyl_algebra" and c: "c\<noteq>0"
 and degree: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
 shows "weighted_degree rho sigma (pbw_symbol(\<lambda>p. smult c (P p)))=bot.Value m \<and>
 leading_form rho sigma (\<lambda>p. smult c (P p))=smult [:c:] (leading_form rho sigma P)"
proof -
 have symbol: "pbw_symbol(\<lambda>p. smult c (P p))=smult [:c:] (pbw_symbol P)"
   by (rule weyl_symbol_smult[OF P])
 have support: "biv_support(smult [:c:] (pbw_symbol P))=biv_support(pbw_symbol P)"
   using c by (auto simp: biv_support_def biv_coeff_def)
 have scalar_degree: "weighted_degree rho sigma (pbw_symbol(\<lambda>p. smult c (P p)))=bot.Value m"
   using degree by (simp only: symbol weighted_degree_def support)
 have vp: "v_degree rho sigma P=m" and vs: "v_degree rho sigma (\<lambda>p. smult c (P p))=m"
   by (simp_all add: v_degree_def degree scalar_degree)
 show ?thesis using scalar_degree
   by (simp add: leading_form_def vp vs symbol weighted_component_smult)
qed

lemma native_equal_top_face_degree_drop:
 fixes Q T::"complex poly_operator"
 assumes Q: "Q\<in>weyl_algebra" and T: "T\<in>weyl_algebra" and positive: "0<m"
 and Qdegree: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value m"
 and Tdegree: "weighted_degree rho sigma (pbw_symbol T)=bot.Value m"
 and face: "leading_form rho sigma Q=leading_form rho sigma T"
 shows "v_degree rho sigma (Q-T)<m"
proof -
 have symbol: "pbw_symbol(Q-T)=pbw_symbol Q-pbw_symbol T" by (rule weyl_symbol_sub[OF Q T])
 have bound: "weighted_degree rho sigma (pbw_symbol(Q-T))\<le>bot.Value m"
   unfolding symbol by (rule weighted_degree_diff_le) (simp_all add: Qdegree Tdegree)
 have vQ: "v_degree rho sigma Q=m" and vT: "v_degree rho sigma T=m"
   by (simp_all add: v_degree_def Qdegree Tdegree)
 have components:
   "weighted_component rho sigma m (pbw_symbol Q)=weighted_component rho sigma m (pbw_symbol T)"
   using face by (simp only: leading_form_def vQ vT)
 have zero: "weighted_component rho sigma m (pbw_symbol(Q-T))=0"
 proof (rule biv_eqI)
   fix i j
   have equality: "biv_coeff(weighted_component rho sigma m (pbw_symbol Q)) i j=
     biv_coeff(weighted_component rho sigma m (pbw_symbol T)) i j" using components by simp
   show "biv_coeff(weighted_component rho sigma m (pbw_symbol(Q-T))) i j=biv_coeff 0 i j"
     using equality by (auto simp: symbol weighted_component_coeff split: if_splits)
 qed
 have unequal: "weighted_degree rho sigma (pbw_symbol(Q-T))\<noteq>bot.Value m"
 proof
   assume degree: "weighted_degree rho sigma (pbw_symbol(Q-T))=bot.Value m"
   have nonzero: "weighted_component rho sigma m (pbw_symbol(Q-T))\<noteq>0"
     by (rule weighted_top_component_nonzero[OF degree])
   show False using nonzero zero by contradiction
 qed
 show ?thesis
 proof (cases "weighted_degree rho sigma (pbw_symbol(Q-T))")
   case Bot
   have degree_zero: "v_degree rho sigma (Q-T)=0"
     by (simp only: v_degree_def Bot; simp)
   show ?thesis using positive by (simp only: degree_zero)
 next
   case (Value n)
   have strict: "n<m" using bound unequal by (simp only: Value; simp)
   have degree_value: "v_degree rho sigma (Q-T)=n"
     by (simp only: v_degree_def Value; simp)
   show ?thesis using strict by (simp only: degree_value)
 qed
qed

lemma mateSubtraction_weight_drop_of_leadingForm_eq:
 fixes P Q::"complex poly_operator" and c::complex
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and positive: "0<m"
 and Qdegree: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value m"
 and Tdegree: "weighted_degree rho sigma (pbw_symbol(\<lambda>p. smult c ((P ^^ k) p)))=bot.Value m"
 and face: "leading_form rho sigma Q=leading_form rho sigma (\<lambda>p. smult c ((P ^^ k) p))"
 shows "v_degree rho sigma (Q-(\<lambda>p. smult c ((P ^^ k) p)))<m"
proof -
 have power_carrier: "(P ^^ k)\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_power) (use P in \<open>simp add: weyl_algebra_def\<close>)
 have term_carrier: "(\<lambda>p. smult c ((P ^^ k) p))\<in>weyl_algebra"
   unfolding weyl_algebra_def
     by (rule op_adjoin_smult) (use power_carrier in \<open>simp add: weyl_algebra_def\<close>)
 show ?thesis
   by (rule native_equal_top_face_degree_drop[OF Q term_carrier positive Qdegree Tdegree face])
qed

lemma mateSubtraction_weight_drop_of_power_face:
 fixes P Q::"complex poly_operator" and c::complex
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and c: "c\<noteq>0"
 and sum: "0<rho+sigma" and positive: "0<int(Suc n)*m"
 and Pdegree: "weighted_degree rho sigma (pbw_symbol P)=bot.Value m"
 and Qdegree: "weighted_degree rho sigma (pbw_symbol Q)=bot.Value(int(Suc n)*m)"
 and face: "leading_form rho sigma Q=smult [:c:] ((leading_form rho sigma P)^Suc n)"
 shows "v_degree rho sigma (Q-(\<lambda>p. smult c ((P ^^ Suc n) p)))<int(Suc n)*m"
proof -
 have power_carrier: "(P ^^ Suc n)\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_power) (use P in \<open>simp add: weyl_algebra_def\<close>)
 have power_degree: "weighted_degree rho sigma (pbw_symbol(P ^^ Suc n))=bot.Value(int(Suc n)*m)"
 and power_face: "leading_form rho sigma (P ^^ Suc n)=(leading_form rho sigma P)^Suc n"
   using leadingForm_pow_succ[where n=n, OF P sum Pdegree] by auto
 have term_degree:
   "weighted_degree rho sigma (pbw_symbol(\<lambda>p. smult c ((P ^^ Suc n) p)))=bot.Value(int(Suc n)*m)"
 and term_face:
   "leading_form rho sigma (\<lambda>p. smult c ((P ^^ Suc n) p))=smult [:c:] (leading_form rho sigma (P ^^ Suc n))"
   using leadingForm_smul[OF power_carrier c power_degree] by auto
 have equal_face: "leading_form rho sigma Q=leading_form rho sigma (\<lambda>p. smult c ((P ^^ Suc n) p))"
   by (simp only: term_face power_face face)
 show ?thesis
   by (rule mateSubtraction_weight_drop_of_leadingForm_eq[OF P Q positive Qdegree term_degree equal_face])
qed

section \<open>Mate Descent\<close>

lemma native_power_commutes:
 "(P ^^ k)(P p)=P((P ^^ k) p)"
proof -
 have "(P ^^ Suc k) p=(P ^^ k)(P p)" by (simp only: funpow_Suc_right comp_apply)
 moreover have "(P ^^ Suc k) p=P((P ^^ k) p)" by simp
 ultimately show ?thesis by simp
qed

lemma mateSubtraction_commutator:
 fixes P Q::"complex poly_operator" and c::complex
 assumes P: "P\<in>weyl_algebra"
 shows "op_comp (Q-(\<lambda>p. smult c ((P ^^ k) p))) P-
 op_comp P (Q-(\<lambda>p. smult c ((P ^^ k) p)))= op_comp Q P- op_comp P Q"
proof (rule ext)
 fix p
 have linear: "poly_linear P" by (rule weyl_linear[OF P])
 have difference: "P(a-b)=P a-P b" for a b
 proof -
   have add: "P(a+(-b))=P a+P(-b)" using linear unfolding poly_linear_def by blast
   show ?thesis using add by (simp only: diff_conv_add_uminus affine_linear_neg_image[OF linear])
 qed
 have scalar: "P(smult c a)=smult c (P a)" for a using linear unfolding poly_linear_def by blast
 show "(op_comp (Q-(\<lambda>p. smult c ((P ^^ k) p))) P-
 op_comp P (Q-(\<lambda>p. smult c ((P ^^ k) p)))) p=(op_comp Q P- op_comp P Q) p"
   by (simp add: op_comp_def difference scalar native_power_commutes algebra_simps)
qed

lemma mateSubtraction_adjoin:
 fixes P Q::"complex poly_operator" and c::complex
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 shows "op_adjoin {P,Q-(\<lambda>p. smult c ((P ^^ k) p))}= op_adjoin {P,Q}"
proof -
 let ?term="\<lambda>p. smult c ((P ^^ k) p)"
 let ?S="op_adjoin {P,Q}" let ?T="op_adjoin {P,Q-?term}"
 have pow_carrier: "(P ^^ k)\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_power) (use P in \<open>simp add: weyl_algebra_def\<close>)
 have term_carrier: "?term\<in>weyl_algebra"
   unfolding weyl_algebra_def
     by (rule op_adjoin_smult) (use pow_carrier in \<open>simp add: weyl_algebra_def\<close>)
 have sub_carrier: "Q-?term\<in>weyl_algebra"
   unfolding weyl_algebra_def
     by (rule op_adjoin.diff) (use Q term_carrier in \<open>simp_all add: weyl_algebra_def\<close>)
 have closedS: "op_subalgebra ?S"
   by (rule op_adjoin_subalgebra) (use P Q in \<open>auto intro: weyl_linear\<close>)
 have closedT: "op_subalgebra ?T"
   by (rule op_adjoin_subalgebra) (use P sub_carrier in \<open>auto intro: weyl_linear\<close>)
 have PS: "P\<in>?S" and QS: "Q\<in>?S" and PT: "P\<in>?T" and QT: "Q-?term\<in>?T"
   by (auto intro: op_adjoin.generator)
 have termS: "?term\<in>?S" by (rule op_adjoin_smult, rule op_adjoin_power, rule PS)
 have subS: "Q-?term\<in>?S" by (rule op_adjoin.diff[OF QS termS])
 have termT: "?term\<in>?T" by (rule op_adjoin_smult, rule op_adjoin_power, rule PT)
 have recovered: "Q\<in>?T" using op_adjoin.add[OF QT termT] by simp
 show ?thesis by (rule equalityI; rule op_adjoin_least)
   (use PS subS closedS PT recovered closedT in auto)
qed

lemma isCounterexamplePair_mateSubtraction:
 fixes P Q::"complex poly_operator" and c::complex
 assumes pair: "is_counterexample_pair P Q"
 shows "is_counterexample_pair P (Q-(\<lambda>p. smult c ((P ^^ k) p)))"
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P- op_comp P Q=id" and nongeneration: "op_adjoin{P,Q}\<noteq>weyl_algebra"
   using pair by (auto simp: is_counterexample_pair_def)
 have power: "(P ^^ k)\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_power) (use P in \<open>simp add: weyl_algebra_def\<close>)
 have power_term: "(\<lambda>p. smult c ((P ^^ k) p))\<in>weyl_algebra"
   unfolding weyl_algebra_def by (rule op_adjoin_smult) (use power in \<open>simp add: weyl_algebra_def\<close>)
 have sub: "Q-(\<lambda>p. smult c ((P ^^ k) p))\<in>weyl_algebra"
   unfolding weyl_algebra_def
     by (rule op_adjoin.diff) (use Q power_term in \<open>simp_all add: weyl_algebra_def\<close>)
 show ?thesis using P sub exact nongeneration
   by (simp add: is_counterexample_pair_def mateSubtraction_commutator[OF P]
       mateSubtraction_adjoin[OF P Q])
qed

section \<open>GGV Joseph Proved\<close>

definition GGVJosephTwoBracketInput :: bool where
  "GGVJosephTwoBracketInput \<longleftrightarrow>
    (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
      (\<forall>rho sigma. is_direction rho sigma \<longrightarrow>
        (\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
          biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0 \<and>
          biv_poisson (leading_form rho sigma P)
            (biv_poisson (leading_form rho sigma P) (leading_form rho sigma R))=0)))"

definition GGVJosephFixedPointInput :: bool where
  "GGVJosephFixedPointInput \<longleftrightarrow>
    (\<forall>P Q R::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
      R\<in>op_adjoin {P,Q} \<longrightarrow> (\<forall>rho sigma. is_direction rho sigma \<longrightarrow>
        biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0 \<longrightarrow>
        biv_poisson (leading_form rho sigma P)
          (biv_poisson (leading_form rho sigma P) (leading_form rho sigma R))=0 \<longrightarrow>
        (\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and>
          biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P)))"

lemma ggv_joseph_two_bracket_proved: "GGVJosephTwoBracketInput"
  unfolding GGVJosephTwoBracketInput_def
proof (intro allI impI)
  fix P Q :: "complex poly_operator" and rho sigma :: int
  assume pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
  have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
    using pair by (auto simp: is_counterexample_pair_def)
  have weight: "0<rho+sigma" using direction by (simp add: is_direction_def)
  have degree: "0<v_degree rho sigma P"
    by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
  show "\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
    biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0 \<and>
    biv_poisson (leading_form rho sigma P)
      (biv_poisson (leading_form rho sigma P) (leading_form rho sigma R))=0"
    by (rule joseph_two_bracket_exists_of_positive_degree[OF P Q exact weight degree])
qed

lemma ggv_joseph_fixed_point_proved: "GGVJosephFixedPointInput"
  unfolding GGVJosephFixedPointInput_def
proof (intro allI impI)
  fix P Q R :: "complex poly_operator" and rho sigma :: int
  assume pair: "is_counterexample_pair P Q" and adjoin: "R\<in>op_adjoin {P,Q}"
    and direction: "is_direction rho sigma"
    and bracket: "biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0"
    and second: "biv_poisson (leading_form rho sigma P)
      (biv_poisson (leading_form rho sigma P) (leading_form rho sigma R))=0"
  have degree: "0<v_degree rho sigma P"
    by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
  have pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value (v_degree rho sigma P)"
    using degree by (cases "weighted_degree rho sigma (pbw_symbol P)") (auto simp: v_degree_def)
  have nz: "leading_form rho sigma P\<noteq>0"
    unfolding leading_form_def by (rule weighted_top_component_nonzero[OF pd])
  have ph: "weighted_homogeneous rho sigma (v_degree rho sigma P) (leading_form rho sigma P)"
    and rh: "weighted_homogeneous rho sigma (v_degree rho sigma R) (leading_form rho sigma R)"
    unfolding leading_form_def by (rule weighted_component_homogeneous)+
  have weight: "0<rho+sigma" using direction by (simp add: is_direction_def)
  show "\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and>
    biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P"
    by (rule poisson_homogeneous_fixed_point_of_two_brackets[OF ph rh nz degree weight bracket second])
qed

lemma ggv_preliminary_companion_proved:
  "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
    (\<forall>rho sigma. is_direction rho sigma \<longrightarrow> (\<exists>F.
      weighted_homogeneous rho sigma (rho+sigma) F \<and>
      biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P))"
  using ggv_joseph_two_bracket_proved ggv_joseph_fixed_point_proved
  unfolding GGVJosephTwoBracketInput_def GGVJosephFixedPointInput_def by blast

section \<open>Proper Power Descent\<close>

lemma weightedDegree_eq_coe_of_vDeg_pos:
 assumes "0<v_degree rho sigma T"
 shows "weighted_degree rho sigma (pbw_symbol T)=bot.Value(v_degree rho sigma T)"
 using assms by (cases "weighted_degree rho sigma (pbw_symbol T)") (simp_all add: v_degree_def)

lemma zero_poisson_mate_power_of_no_proper_power:
 fixes P T::"complex poly_operator"
 assumes direction: "is_direction rho sigma" and pair: "is_counterexample_pair P T"
 and zero: "biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)=0"
 and no_power: "\<And>d S mu. 1<d \<Longrightarrow> mu\<noteq>0 \<Longrightarrow> leading_form rho sigma P\<noteq>[:[:mu:]:]*S^d"
 shows "\<exists>nu::complex. \<exists>n::nat. nu\<noteq>0 \<and>
 v_degree rho sigma T=int(Suc n)*v_degree rho sigma P \<and>
 leading_form rho sigma T=smult [:nu:] ((leading_form rho sigma P)^Suc n)"
proof -
 have Ppos: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Tpos: "0<v_degree rho sigma T"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 let ?m="nat(v_degree rho sigma P)" let ?omega="nat(v_degree rho sigma T)"
 have m: "0<?m" and omega: "0<?omega" using Ppos Tpos by simp_all
 have mc: "int ?m=v_degree rho sigma P" and oc: "int ?omega=v_degree rho sigma T"
   using Ppos Tpos by simp_all
 have Phom: "weighted_homogeneous rho sigma (int ?m) (leading_form rho sigma P)"
   unfolding mc leading_form_def by (rule weighted_component_homogeneous)
 have Thom: "weighted_homogeneous rho sigma (int ?omega) (leading_form rho sigma T)"
   unfolding oc leading_form_def by (rule weighted_component_homogeneous)
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use m mc in simp)
 have Tnz: "leading_form rho sigma T\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use omega oc in simp)
 obtain c where c: "c\<noteq>0"
 and power: "(leading_form rho sigma T)^?m=[:[:c:]:]*(leading_form rho sigma P)^?omega"
   using homogeneous_poisson_power_ratio[OF m omega Tnz Pnz Thom Phom zero] by auto
 obtain nu k where nu: "nu\<noteq>0" and exponent: "?omega=?m*k"
 and shape: "leading_form rho sigma T=[:[:nu:]:]*(leading_form rho sigma P)^k"
   using scalar_power_of_no_proper_power[OF m Tnz Pnz c power no_power] by auto
 have k: "0<k" using omega exponent by (cases k) auto
 obtain n where kn: "k=Suc n" using k by (cases k) auto
 have weight: "v_degree rho sigma T=int(Suc n)*v_degree rho sigma P"
   using mc oc exponent by (simp add: kn algebra_simps)
 have face: "leading_form rho sigma T=smult [:nu:] ((leading_form rho sigma P)^Suc n)"
   using shape by (simp add: kn)
 show ?thesis by (intro exI[of _ nu] exI[of _ n]) (use nu weight face in blast)
qed

lemma counterexample_impossible_of_power_face_descent:
 fixes P Q::"complex poly_operator"
 assumes direction: "is_direction rho sigma" and pair: "is_counterexample_pair P Q"
 and one: "\<And>T. is_counterexample_pair P T \<Longrightarrow>
 biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)\<noteq>1"
 and zero_power: "\<And>T. is_counterexample_pair P T \<Longrightarrow>
 biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)=0 \<Longrightarrow>
 \<exists>c::complex. \<exists>n::nat. c\<noteq>0 \<and> v_degree rho sigma T=int(Suc n)*v_degree rho sigma P \<and>
 leading_form rho sigma T=smult [:c:] ((leading_form rho sigma P)^Suc n)"
 shows False
proof -
 have induction:
   "\<forall>T::complex poly_operator. nat(v_degree rho sigma T)=n \<longrightarrow> is_counterexample_pair P T \<longrightarrow> False"
   for n::nat
 proof (induction n rule: less_induct)
   case (less n)
   show ?case
   proof (intro allI impI)
     fix T::"complex poly_operator"
     assume measure: "nat(v_degree rho sigma T)=n" and counterexample: "is_counterexample_pair P T"
     have P: "P\<in>weyl_algebra" and T: "T\<in>weyl_algebra"
     and exact: "op_comp T P- op_comp P T=id"
       using counterexample by (auto simp: is_counterexample_pair_def)
     have Ppos: "0<v_degree rho sigma P"
       by (rule counterexample_vDeg_pos_all_directions[OF counterexample direction])
     have Tpos: "0<v_degree rho sigma T"
       by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF counterexample] direction])
     have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
     have alternatives: "biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)=0 \<or>
       biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)=1"
       by (rule exactPair_leadingPoisson_zero_or_one[OF P T sum exact])
     have zero: "biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)=0"
       using alternatives one[OF counterexample] by blast
     obtain c k where c: "c\<noteq>0" and weight: "v_degree rho sigma T=int(Suc k)*v_degree rho sigma P"
     and face: "leading_form rho sigma T=smult [:c:] ((leading_form rho sigma P)^Suc k)"
       using zero_power[OF counterexample zero] by auto
     let ?T'="T-(\<lambda>p. smult c ((P ^^ Suc k) p))"
     have successor: "is_counterexample_pair P ?T'"
       by (rule isCounterexamplePair_mateSubtraction[OF counterexample])
     have next_positive: "0<v_degree rho sigma ?T'"
       by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF successor] direction])
     have Pdegree: "weighted_degree rho sigma (pbw_symbol P)=bot.Value(v_degree rho sigma P)"
       by (rule weightedDegree_eq_coe_of_vDeg_pos[OF Ppos])
     have Tdegree:
       "weighted_degree rho sigma (pbw_symbol T)=bot.Value(int(Suc k)*v_degree rho sigma P)"
       using weightedDegree_eq_coe_of_vDeg_pos[OF Tpos] by (simp only: weight)
     have positive: "0<int(Suc k)*v_degree rho sigma P" using Tpos by (simp only: weight)
     have drop: "v_degree rho sigma ?T'<v_degree rho sigma T"
       using mateSubtraction_weight_drop_of_power_face[OF P T c sum positive Pdegree Tdegree face]
       by (simp only: weight)
     have nonnegative: "0\<le>v_degree rho sigma ?T'" using next_positive by arith
     have nat_drop: "nat(v_degree rho sigma ?T')<nat(v_degree rho sigma T)"
       using drop by (simp only: nat_less_eq_zless[OF nonnegative])
     have smaller: "nat(v_degree rho sigma ?T')<n" using nat_drop by (simp only: measure)
     have previous: "\<forall>U::complex poly_operator. nat(v_degree rho sigma U)=nat(v_degree rho sigma ?T') \<longrightarrow>
       is_counterexample_pair P U \<longrightarrow> False"
       by (rule less.IH[OF smaller])
     show False using previous[rule_format, of ?T'] successor by simp
   qed
 qed
 have initial: "\<forall>T::complex poly_operator. nat(v_degree rho sigma T)=nat(v_degree rho sigma Q) \<longrightarrow>
   is_counterexample_pair P T \<longrightarrow> False"
   by (rule induction)
 show False using initial[rule_format, of Q] pair by simp
qed

lemma counterexample_face_is_scalar_proper_power_of_bracket_one_exclusion:
 fixes P Q::"complex poly_operator"
 assumes direction: "is_direction rho sigma" and pair: "is_counterexample_pair P Q"
 and one: "\<And>T. is_counterexample_pair P T \<Longrightarrow>
 biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)\<noteq>1"
 shows "\<exists>d::nat. \<exists>S mu. 1<d \<and> mu\<noteq>0 \<and> leading_form rho sigma P=[:[:mu:]:]*S^d"
proof (rule ccontr)
 assume absent: "\<not>(\<exists>d::nat. \<exists>S mu. 1<d \<and> mu\<noteq>0 \<and> leading_form rho sigma P=[:[:mu:]:]*S^d)"
 have no_power: "leading_form rho sigma P\<noteq>[:[:mu:]:]*S^d" if "1<d" "mu\<noteq>0" for d S mu
   using absent that by blast
 show False
 proof (rule counterexample_impossible_of_power_face_descent[OF direction pair one])
   fix T assume counterexample: "is_counterexample_pair P T"
     and zero: "biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)=0"
   show "\<exists>c::complex. \<exists>n::nat. c\<noteq>0 \<and> v_degree rho sigma T=int(Suc n)*v_degree rho sigma P \<and>
     leading_form rho sigma T=smult [:c:] ((leading_form rho sigma P)^Suc n)"
     by (rule zero_poisson_mate_power_of_no_proper_power[OF direction counterexample zero no_power])
 qed
qed

lemma ggv_proper_power_of_local_bracket_one_exclusion:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and one: "\<And>T. is_counterexample_pair P T \<Longrightarrow>
 biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)\<noteq>1"
 shows "\<exists>mu::complex. \<exists>k::nat. \<exists>R::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k"
proof -
 obtain k R mu where k: "1<k" and mu: "mu\<noteq>0"
 and shape: "leading_form rho sigma P=[:[:mu:]:]*R^k"
   using counterexample_face_is_scalar_proper_power_of_bracket_one_exclusion[OF direction pair one]
     by auto
 have Ppos: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF Ppos])
 have Rnz: "R\<noteq>0" using Pnz shape k by auto
 have support: "biv_support(leading_form rho sigma P)=biv_support(R^k)"
   by (simp add: shape biv_support_def biv_coeff_def mu)
 have Phom: "weighted_homogeneous rho sigma (v_degree rho sigma P) (leading_form rho sigma P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have powerhom: "weighted_homogeneous rho sigma (v_degree rho sigma P) (R^k)"
   using Phom support by (simp only: weighted_homogeneous_def)
 have positive: "0<k" using k by arith
 obtain m where hom: "weighted_homogeneous rho sigma m R"
   using weighted_homogeneous_root_of_power[OF Rnz positive powerhom] by auto
 show ?thesis by (intro exI[of _ mu] exI[of _ k] exI[of _ R] exI[of _ m])
   (use mu k Rnz hom shape in auto)
qed

lemma ggv_proper_power_input_proved:
 "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k))"
proof (intro allI impI)
 fix P Q::"complex poly_operator" and rho sigma::int
 assume pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 show "\<exists>mu::complex. \<exists>k::nat. \<exists>R::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k"
 proof (rule ggv_proper_power_of_local_bracket_one_exclusion[OF pair direction])
   fix T assume counterexample: "is_counterexample_pair P T"
   show "biv_poisson(leading_form rho sigma T)(leading_form rho sigma P)\<noteq>1"
     by (rule ggv_bracket_one_input_proved[OF counterexample direction])
 qed
qed

section \<open>GGV Companion Proved\<close>

definition GGVProperPowerInput::bool where
 "GGVProperPowerInput \<longleftrightarrow>
 (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k)))"

definition GGVPreliminaryCompanionInput::bool where
 "GGVPreliminaryCompanionInput \<longleftrightarrow>
 (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>F::complex bivariate. weighted_homogeneous rho sigma (rho+sigma) F \<and>
 biv_poisson(leading_form rho sigma P) F=leading_form rho sigma P)))"

lemma native_homogeneous_scalar_multiple:
 fixes F::"complex bivariate" and c::complex
 assumes hom: "weighted_homogeneous rho sigma m F"
 shows "weighted_homogeneous rho sigma m ([:[:c:]:]*F)"
 unfolding weighted_homogeneous_def
proof (intro ballI)
 fix e assume member: "e\<in>biv_support([:[:c:]:]*F)"
 have raw: "e\<in>biv_support F" using member by (auto simp: biv_support_def biv_coeff_def)
 show "pair_weight rho sigma e=m" using hom raw unfolding weighted_homogeneous_def by blast
qed

lemma ggv_companion_of_source_inputs:
 assumes power: "GGVProperPowerInput" and preliminary: "GGVPreliminaryCompanionInput"
 shows "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R F::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 weighted_homogeneous rho sigma (rho+sigma) F \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k \<and> biv_poisson R F=R))"
proof (intro allI impI)
 fix P Q::"complex poly_operator" and rho sigma::int
 assume pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 obtain mu k R m where mu: "mu\<noteq>0" and k: "2\<le>k" and R: "R\<noteq>0"
 and Rhom: "weighted_homogeneous rho sigma m R"
 and shape: "leading_form rho sigma P=[:[:mu:]:]*R^k"
   using power pair direction unfolding GGVProperPowerInput_def by blast
 obtain F where Fhom: "weighted_homogeneous rho sigma (rho+sigma) F"
 and bracket: "biv_poisson(leading_form rho sigma P) F=leading_form rho sigma P"
   using preliminary pair direction unfolding GGVPreliminaryCompanionInput_def by blast
 let ?F="[:[:of_nat k:]:]*F"
 have hom: "weighted_homogeneous rho sigma (rho+sigma) ?F"
   by (rule native_homogeneous_scalar_multiple[OF Fhom])
 have positive: "0<k" using k by arith
 have power_bracket: "biv_poisson([:[:mu:]:]*R^k) F=[:[:mu:]:]*R^k"
   using bracket by (simp only: shape)
 have companion: "biv_poisson R ?F=R"
   by (rule poisson_power_companion_cancel[OF mu positive R power_bracket])
 show "\<exists>mu::complex. \<exists>k::nat. \<exists>R F::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 weighted_homogeneous rho sigma (rho+sigma) F \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k \<and> biv_poisson R F=R"
   by (intro exI[of _ mu] exI[of _ k] exI[of _ R] exI[of _ ?F] exI[of _ m])
      (use mu k R Rhom hom shape companion in blast)
qed

lemma ggv_companion_proved:
 "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R F::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 weighted_homogeneous rho sigma (rho+sigma) F \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k \<and> biv_poisson R F=R))"
proof -
 have power: "GGVProperPowerInput"
   using ggv_proper_power_input_proved by (simp only: GGVProperPowerInput_def)
 have preliminary: "GGVPreliminaryCompanionInput"
   using ggv_preliminary_companion_proved by (simp only: GGVPreliminaryCompanionInput_def)
 show ?thesis by (rule ggv_companion_of_source_inputs[OF power preliminary])
qed

section \<open>GGV Case Field Adapter\<close>

text \<open>Adapters unpacking the GGV case-split and degree-bound interfaces for
downstream exclusion proofs.\<close>

lemma uniform_degree_bound_of_degree_gcd:
 fixes P Q::"complex poly_operator"
 assumes degree_bound: "\<And>P Q::complex poly_operator. is_counterexample_pair P Q \<Longrightarrow>
   15<gcd (total_degree P) (total_degree Q)"
   and pair: "is_counterexample_pair P Q"
 shows "16\<le>total_degree P"
proof -
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 1 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 let ?S="biv_support (pbw_symbol P)"
 let ?W="pair_weight 1 1 ` ?S"
 have nonempty: "?S\<noteq>{}"
   using positive by (auto simp: v_degree_def weighted_degree_def)
 have max_positive: "0<Max ?W"
   using positive nonempty by (simp add: v_degree_def weighted_degree_def)
 have attained: "Max ?W\<in>?W"
   by (rule Max_in) (use nonempty in auto)
 obtain u where image_eq: "Max ?W=pair_weight 1 1 u" and member: "u\<in>?S"
   using attained by (rule imageE)
 have weight: "pair_weight 1 1 u=Max ?W" by (rule sym[OF image_eq])
 have positive_integer: "0<int(fst u+snd u)"
   using max_positive weight by (simp only: pair_weight_def mult_1_right of_nat_add; linarith)
 have positive_sum: "0<fst u+snd u"
   using positive_integer by (simp only: of_nat_0_less_iff)
 have image_member: "(\<lambda>u. fst u+snd u) u\<in>(\<lambda>u. fst u+snd u) ` ?S"
   by (rule imageI[OF member])
 have bound: "fst u+snd u\<le>total_degree P"
   unfolding total_degree_def by (rule Max_ge) (simp, rule insertI2[OF image_member])
 have nonzero: "total_degree P\<noteq>0" using positive_sum bound by arith
 have gcd_bound: "gcd (total_degree P) (total_degree Q)\<le>total_degree P"
   by (rule gcd_le1_nat[OF nonzero])
 have lower: "15<gcd (total_degree P) (total_degree Q)"
   by (rule degree_bound[OF pair])
 show ?thesis using lower gcd_bound by arith
qed

lemma preliminary_companion_of_power_companion_field:
 assumes companion: "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R F::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 weighted_homogeneous rho sigma (rho+sigma) F \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k \<and> biv_poisson R F=R))"
 shows "GGVPreliminaryCompanionInput"
 unfolding GGVPreliminaryCompanionInput_def
proof (intro allI impI)
 fix P Q::"complex poly_operator" and rho sigma::int
 assume pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 obtain mu k R F m where k: "2\<le>k"
   and homogeneous: "weighted_homogeneous rho sigma (rho+sigma) F"
   and face: "leading_form rho sigma P=[:[:mu:]:]*R^k"
   and bracket: "biv_poisson R F=R"
   using companion pair direction by blast
 let ?G="[:[:inverse(of_nat k::complex):]:]*F"
 have Ghom: "weighted_homogeneous rho sigma (rho+sigma) ?G"
   by (rule native_homogeneous_scalar_multiple[OF homogeneous])
 have positive: "0<k" using k by arith
 have scalar_nonzero: "(of_nat k::complex)\<noteq>0" using positive by simp
 have exponent: "Suc(k-1)=k" using positive by arith
 have power: "R^(k-1)*R=R^k"
   using power_Suc2[of R "k-1"] by (simp only: exponent)
 have scalar_inverse: "[:[:inverse(of_nat k::complex):]:]*(of_nat k::complex bivariate)=1"
   using scalar_nonzero by (simp add: of_nat_poly one_pCons)
 have Gbracket: "biv_poisson (leading_form rho sigma P) ?G=leading_form rho sigma P"
 proof -
   have "biv_poisson (leading_form rho sigma P) ?G =
     [:[:mu:]:]*([:[:inverse(of_nat k::complex):]:]*(of_nat k*R^(k-1)*R))"
     by (simp only: face; subst biv_poisson_const_left; subst biv_poisson_const_right;
       subst poisson_power_left; subst bracket; rule refl)
   also have "...=[:[:mu:]:]*(
     ([:[:inverse(of_nat k::complex):]:] * (of_nat k::complex bivariate))*(R^(k-1)*R))"
     by (simp only: mult.assoc)
   also have "...=[:[:mu:]:]*R^k" by (simp only: scalar_inverse power mult_1_left)
   also have "...=leading_form rho sigma P" by (rule face[symmetric])
   finally show ?thesis .
 qed
 show "\<exists>F::complex bivariate. weighted_homogeneous rho sigma (rho+sigma) F \<and>
   biv_poisson (leading_form rho sigma P) F=leading_form rho sigma P"
   by (intro exI[of _ ?G] conjI) (rule Ghom, rule Gbracket)
qed

lemma preliminary_companion_from_actual_GGV_companion:
 "GGVPreliminaryCompanionInput"
 by (rule preliminary_companion_of_power_companion_field[OF ggv_companion_proved])

section \<open>Symbol Operator Preliminary\<close>

lemma symbolLinearMap_surjective:
 fixes F::"complex bivariate"
 shows "\<exists>T::complex poly_operator. T\<in>weyl_algebra \<and> pbw_symbol T=F"
proof -
 let ?T="finite_normal_sum (biv_support F) (\<lambda>u. biv_coeff F (fst u)(snd u))"
 have carrier: "?T\<in>weyl_algebra" by (rule finite_normal_sum_in_weyl[OF finite_biv_support])
 have symbol: "pbw_symbol ?T=F"
   by (simp only: pbw_symbol_finite_normal_sum[OF finite_biv_support] biv_reconstruct)
 show ?thesis by (intro exI[of _ ?T] conjI carrier symbol)
qed

lemma native_weighted_homogeneous_degree:
 assumes hom: "weighted_homogeneous rho sigma m F" and nz: "F\<noteq>0"
 shows "weighted_degree rho sigma F=bot.Value m"
proof -
 have nonempty: "biv_support F\<noteq>{}" using nz by (simp only: biv_support_empty_iff not_False_eq_True)
 obtain u where member: "u\<in>biv_support F" using nonempty by blast
 have constant_weight: "pair_weight rho sigma u=m"
   using hom member unfolding weighted_homogeneous_def by blast
 have attained: "m\<in>pair_weight rho sigma`biv_support F"
   by (simp only: constant_weight[symmetric]; rule imageI[OF member])
 have subset: "pair_weight rho sigma`biv_support F\<subseteq>{m}"
   using hom unfolding weighted_homogeneous_def by auto
 have weights: "pair_weight rho sigma`biv_support F={m}"
   by (rule subset_antisym[OF subset]) (use attained in auto)
 show ?thesis by (simp only: weighted_degree_def; simp add: nz nonempty weights)
qed

lemma native_homogeneous_component_self:
 assumes hom: "weighted_homogeneous rho sigma m F"
 shows "weighted_component rho sigma m F=F"
proof (rule biv_eqI)
 fix i j
 show "biv_coeff(weighted_component rho sigma m F)i j=biv_coeff F i j"
   using hom by (auto simp: weighted_component_coeff weighted_homogeneous_def biv_support_def)
qed

lemma weightedHomogeneous_symbol_has_operator:
 fixes F::"complex bivariate"
 assumes hom: "weighted_homogeneous rho sigma m F" and nz: "F\<noteq>0"
 shows "\<exists>T::complex poly_operator. T\<in>weyl_algebra \<and> pbw_symbol T=F \<and> v_degree rho sigma T=m"
proof -
 obtain T where carrier: "T\<in>weyl_algebra" and symbol: "pbw_symbol T=F"
   using symbolLinearMap_surjective[of F] by blast
 have degree: "weighted_degree rho sigma (pbw_symbol T)=bot.Value m"
   by (simp only: symbol; rule native_weighted_homogeneous_degree[OF hom nz])
 have v: "v_degree rho sigma T=m" by (simp only: v_degree_def degree; simp)
 show ?thesis by (intro exI[of _ T]) (use carrier symbol v in blast)
qed

definition GGVOperatorPreliminaryInput::bool where
 "GGVOperatorPreliminaryInput \<longleftrightarrow>
 (\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>T::complex poly_operator. T\<in>weyl_algebra \<and> v_degree rho sigma T=rho+sigma \<and>
 weighted_homogeneous rho sigma (rho+sigma)(pbw_symbol T) \<and>
 weighted_component rho sigma (v_degree rho sigma P+v_degree rho sigma T-(rho+sigma))
   (pbw_symbol(op_comp P T-op_comp T P))=leading_form rho sigma P)))"

lemma ggv_operator_preliminary_of_symbol_input:
 assumes source: "GGVPreliminaryCompanionInput"
 shows "GGVOperatorPreliminaryInput"
 unfolding GGVOperatorPreliminaryInput_def
proof (intro allI impI)
 fix P Q::"complex poly_operator" and rho sigma::int
 assume pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 obtain F where hom: "weighted_homogeneous rho sigma (rho+sigma) F"
 and fixed: "biv_poisson(leading_form rho sigma P)F=leading_form rho sigma P"
   using source pair direction unfolding GGVPreliminaryCompanionInput_def by blast
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have positive: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Pnz: "leading_form rho sigma P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF positive])
 have Fnz: "F\<noteq>0" using fixed Pnz by (auto simp: biv_poisson_def)
 obtain T where T: "T\<in>weyl_algebra" and symbol: "pbw_symbol T=F" and Tdegree: "v_degree rho sigma T=rho+sigma"
   using weightedHomogeneous_symbol_has_operator[OF hom Fnz] by blast
 have Tface: "leading_form rho sigma T=F"
   by (simp only: leading_form_def Tdegree symbol native_homogeneous_component_self[OF hom])
 have bracket: "biv_poisson(leading_form rho sigma P)(leading_form rho sigma T)\<noteq>0"
   by (simp only: Tface fixed Pnz not_False_eq_True)
 have result: "v_degree rho sigma (op_comp P T-op_comp T P)=v_degree rho sigma P \<and>
   leading_form rho sigma (op_comp P T-op_comp T P)=leading_form rho sigma P"
   using leading_form_commutator[OF T P sum bracket] by (simp add: Tdegree Tface fixed)
 have component: "weighted_component rho sigma (v_degree rho sigma P+v_degree rho sigma T-(rho+sigma))
   (pbw_symbol(op_comp P T-op_comp T P))=leading_form rho sigma P"
   using result by (simp only: leading_form_def Tdegree; simp)
 show "\<exists>T::complex poly_operator. T\<in>weyl_algebra \<and> v_degree rho sigma T=rho+sigma \<and>
 weighted_homogeneous rho sigma (rho+sigma)(pbw_symbol T) \<and>
 weighted_component rho sigma (v_degree rho sigma P+v_degree rho sigma T-(rho+sigma))
   (pbw_symbol(op_comp P T-op_comp T P))=leading_form rho sigma P"
   by (intro exI[of _ T]) (use T Tdegree hom symbol component in blast)
qed

end
