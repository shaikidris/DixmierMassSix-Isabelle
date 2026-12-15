theory Ramified_Normalized_Corner_Descent
  imports Ramified_Corner_Thresholds Ramified_Companion_Budget Ramified_Cut_History
    Ramified_Slope_Alignment Polynomial_Ramified_Lift Ramified_Joseph_Companion
    Face_Slope_Geometry
begin

text \<open>Ramified lower face ending points, full-root cut common slopes, normalized corner
geometry and positive weights, lower successors, and finite-cut corner descent.\<close>

section \<open>Ramified Lower Face Ending Point\<close>

lemma ramified_strict_lower_face_order_le_preserved_point:
 assumes l: "0<l" and r: "0<r" and strict: "rho*s<r*sigma"
 and old: "ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
 and tie: "ramified_weight l r s p=ramified_weight l r s E"
 shows "snd p\<le>snd E"
proof -
 have scaledtie: "rho*ramified_weight l r s p=rho*ramified_weight l r s E"
   by (rule arg_cong[OF tie])
 have identity: "r*(ramified_weight l rho sigma p-ramified_weight l rho sigma E)=
   (int l*(r*sigma-rho*s))*(int(snd p)-int(snd E))"
   using scaledtie
     by (simp only: ramified_weight_def fst_conv snd_conv split_beta algebra_simps; linarith)
 have factor: "0<int l*(r*sigma-rho*s)" using l strict by simp
 have product: "r*(ramified_weight l rho sigma p-ramified_weight l rho sigma E)\<le>0"
   by (rule mult_nonneg_nonpos) (use r old in auto)
 have bound: "(int l*(r*sigma-rho*s))*(int(snd p)-int(snd E))\<le>(int l*(r*sigma-rho*s))*0"
   using product by (simp only: identity mult_0_right)
 have "int(snd p)-int(snd E)\<le>0" by (rule iffD1[OF mult_le_cancel_left_pos[OF factor] bound])
 then show ?thesis by simp
qed

lemma ramified_strict_lower_face_preserved_point_min_grade:
 assumes l: "0<l" and r: "0<r" and sum: "0<r+s" and strict: "rho*s<r*sigma"
 and old: "ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
 and tie: "ramified_weight l r s p=ramified_weight l r s E"
 shows "fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
proof -
 have order: "snd p\<le>snd E"
   by (rule ramified_strict_lower_face_order_le_preserved_point[OF l r strict old tie])
 have identity: "r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))=
   (int l*(r+s))*(int(snd E)-int(snd p))"
   using tie
     by (simp only: ramified_weight_def fst_conv snd_conv split_beta algebra_simps; linarith)
 have product: "0\<le>(int l*(r+s))*(int(snd E)-int(snd p))" using l sum order by simp
 have bound: "r*0\<le>r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))"
   using product by (simp only: identity mult_0_right)
 have "0\<le>(fst p-int l*int(snd p))-(fst E-int l*int(snd E))"
   by (rule iffD1[OF mult_le_cancel_left_pos[OF r] bound])
 then show ?thesis by arith
qed

lemma ramified_strict_lower_face_canonical_degree_at_preserved_point:
 assumes l: "0<l" and r: "0<r" and strict: "rho*s<r*sigma"
 and P: "P\<in>ramified_operator_algebra l" and member: "E\<in>ramified_pbw_support l P"
 and top: "ramified_weight l r s E=ramified_weight_deg l r s P"
 and old:
   "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
 shows "degree(ramified_top_face_polynomial l r s P)=snd E \<and> ramified_pbw_top_laurent l P(snd E)=fst E"
proof -
 have upper: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l r s p\<le>ramified_weight_deg l r s P"
   using ramified_weight_deg_upper by blast
 note data = ramified_face_point_top_laurent_at_order[OF r member top upper]
 have index: "snd E\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)" and coord:
   "ramified_pbw_top_laurent l P(snd E)=fst E"
 and ending:
   "ramified_weight l r s (ramified_pbw_top_laurent l P(snd E),snd E)=ramified_weight_deg l r s P"
   using data by auto
 have largest: "j\<le>snd E" if index: "j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 and tie:
   "ramified_weight l r s (ramified_pbw_top_laurent l P j,j)=ramified_weight_deg l r s P" for j
 proof -
   have member: "(ramified_pbw_top_laurent l P j,j)\<in>ramified_pbw_support l P"
     by (rule ramified_pbw_top_laurent_support[OF index])
   have oldbound:
     "ramified_weight l rho sigma (ramified_pbw_top_laurent l P j,j)\<le>ramified_weight l rho sigma E"
     by (rule old[OF member])
   have weight: "ramified_weight l r s (ramified_pbw_top_laurent l P j,j)=ramified_weight l r s E"
     using tie top by simp
   show ?thesis
     using ramified_strict_lower_face_order_le_preserved_point[OF l r strict oldbound weight]
       by simp
 qed
 have endingraw:
   "r*ramified_pbw_top_laurent l P(snd E)+int l*s*int(snd E)=ramified_weight_deg l r s P"
   using ending by (simp only: ramified_weight_def fst_conv snd_conv)
 have largestset:
   "\<forall>j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P). r*ramified_pbw_top_laurent l P j+int l*s*int j=ramified_weight_deg l r s P \<longrightarrow> j\<le>snd E"
   using largest by (auto simp: ramified_weight_def)
 have degree: "degree(ramified_top_face_polynomial l r s P)=snd E"
   by (rule ramified_top_face_polynomial_nat_degree_of_endpoint[OF index endingraw largestset])
 show ?thesis by (rule conjI[OF degree coord])
qed

lemma ramified_normalized_corner_new_face_weight_ratio:
 fixes l d n h::nat
 assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Ptop: "ramified_weight l r s (int d*(int l*int h-1),d*h)=ramified_weight_deg l r s P"
 and Qtop: "ramified_weight l r s (int n*(int l*int h-1),n*h)=ramified_weight_deg l r s Q"
 shows "ramified_weight_deg l r s Q*int d=ramified_weight_deg l r s P*int n"
proof -
 have normalized: "ramified_weight l r s (int n*(int l*int h-1),n*h)*int d=
   ramified_weight l r s (int d*(int l*int h-1),d*h)*int n"
   by (simp only: ramified_weight_def fst_conv snd_conv of_nat_mult; Groebner_Basis.algebra)
 show ?thesis using normalized by (simp only: Ptop Qtop)
qed

section \<open>Ramified Full Root Cut Common Slope\<close>

lemma ramified_full_root_cut_exists_common_early_slope:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and fullP:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
 and fullQ:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
 and E:
   "E=(ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P)),degree(ramified_top_face_polynomial l rho sigma P))"
 and F:
   "F=(ramified_pbw_top_laurent l Q(degree(ramified_top_face_polynomial l rho sigma Q)),degree(ramified_top_face_polynomial l rho sigma Q))"
 and Egrade: "fst E-int l*int(snd E)<0" and Fgrade: "fst F-int l*int(snd F)<0"
 and Eorder: "2\<le>snd E" and Forder: "2\<le>snd F" and parallel: "int(snd E)*fst F=int(snd F)*fst E"
 shows "\<exists>t::rat. 0<t \<and> t< of_nat l* of_int(rho+sigma) \<and>
   (\<forall>p\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). of_int(ramified_weight l rho sigma p)-t* of_nat(snd p)\<le> of_int(ramified_weight_deg l rho sigma P)-t* of_nat(snd E)) \<and>
   (\<forall>q\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). of_int(ramified_weight l rho sigma q)-t* of_nat(snd q)\<le> of_int(ramified_weight_deg l rho sigma Q)-t* of_nat(snd F)) \<and>
   (\<exists>BP\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). snd BP<snd E \<and> of_int(ramified_weight l rho sigma BP)-t* of_nat(snd BP)= of_int(ramified_weight_deg l rho sigma P)-t* of_nat(snd E)) \<and>
   (\<exists>BQ\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). snd BQ<snd F \<and> of_int(ramified_weight l rho sigma BQ)-t* of_nat(snd BQ)= of_int(ramified_weight_deg l rho sigma Q)-t* of_nat(snd F))"
proof -
 let ?C="ramified_cut_aut l rho sigma c"
 let ?VP="ramified_weight_deg l rho sigma P" let ?VQ="ramified_weight_deg l rho sigma Q"
 have PC: "?C P\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l P])
 have QC: "?C Q\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l Q])
 note Ps = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l P rho div sum Pnz fullP]
 note Qs = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l Q rho div sum Qnz fullQ]
 have EP: "E\<in>ramified_pbw_support l (?C P)" and Et: "ramified_weight l rho sigma E=?VP"
 and Estart: "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p=?VP \<Longrightarrow> snd E\<le>snd p"
   using Ps by (auto simp only: E fst_conv snd_conv split_beta prod.collapse)
 have FQ: "F\<in>ramified_pbw_support l (?C Q)" and Ft: "ramified_weight l rho sigma F=?VQ"
 and Fstart: "\<And>p. p\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma p=?VQ \<Longrightarrow> snd F\<le>snd p"
   using Qs by (auto simp only: F fst_conv snd_conv split_beta prod.collapse)
 have Pw: "ramified_weight_deg l rho sigma (?C P)=?VP"
   by (rule ramified_cut_aut_weight_deg_eq[OF l P rho div sum Pnz])
 have Qw: "ramified_weight_deg l rho sigma (?C Q)=?VQ"
   by (rule ramified_cut_aut_weight_deg_eq[OF l Q rho div sum Qnz])
 have cutexact: "laurent_comp (?C Q)(?C P)-laurent_comp (?C P)(?C Q)=id"
   by (rule ramified_cut_aut_exact_pair[OF l P Q exact])
 have Pupper: "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p\<le>?VP"
   using ramified_weight_deg_upper[where l=l and T="?C P" and rho=rho and sigma=sigma]
     by (simp only: Pw)
 have Qupper: "\<And>p. p\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma p\<le>?VQ"
   using ramified_weight_deg_upper[where l=l and T="?C Q" and rho=rho and sigma=sigma]
     by (simp only: Qw)
 show ?thesis
   by (rule ramified_exact_pair_exists_common_early_adjacent_face[OF l rho sum PC QC cutexact EP FQ Et Ft Egrade Fgrade Eorder Forder parallel Pupper Qupper Estart Fstart])
qed

lemma ramified_full_root_cut_exists_primitive_common_face:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and fullP:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
 and fullQ:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
 and E:
   "E=(ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P)),degree(ramified_top_face_polynomial l rho sigma P))"
 and F:
   "F=(ramified_pbw_top_laurent l Q(degree(ramified_top_face_polynomial l rho sigma Q)),degree(ramified_top_face_polynomial l rho sigma Q))"
 and Egrade: "fst E-int l*int(snd E)<0" and Fgrade: "fst F-int l*int(snd F)<0"
 and Eorder: "2\<le>snd E" and Forder: "2\<le>snd F" and parallel: "int(snd E)*fst F=int(snd F)*fst E"
 shows "\<exists>r s::int. is_direction r s \<and> 0<r \<and>
   ramified_weight l r s E=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   ramified_weight l r s F=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   (\<exists>BP\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). snd BP<snd E \<and> ramified_weight l r s BP=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)) \<and>
   (\<exists>BQ\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). snd BQ<snd F \<and> ramified_weight l r s BQ=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q))"
proof -
 let ?C="ramified_cut_aut l rho sigma c"
 let ?VP="ramified_weight_deg l rho sigma P" let ?VQ="ramified_weight_deg l rho sigma Q"
 have PC: "?C P\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l P])
 have QC: "?C Q\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l Q])
 note Ps = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l P rho div sum Pnz fullP]
 note Qs = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l Q rho div sum Qnz fullQ]
 have EP: "E\<in>ramified_pbw_support l (?C P)" and Et: "ramified_weight l rho sigma E=?VP"
 and Estart: "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p=?VP \<Longrightarrow> snd E\<le>snd p"
   using Ps by (auto simp only: E fst_conv snd_conv split_beta prod.collapse)
 have FQ: "F\<in>ramified_pbw_support l (?C Q)" and Ft: "ramified_weight l rho sigma F=?VQ"
 and Fstart: "\<And>p. p\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma p=?VQ \<Longrightarrow> snd F\<le>snd p"
   using Qs by (auto simp only: F fst_conv snd_conv split_beta prod.collapse)
 have Pw: "ramified_weight_deg l rho sigma (?C P)=?VP"
   by (rule ramified_cut_aut_weight_deg_eq[OF l P rho div sum Pnz])
 have Qw: "ramified_weight_deg l rho sigma (?C Q)=?VQ"
   by (rule ramified_cut_aut_weight_deg_eq[OF l Q rho div sum Qnz])
 have cutexact: "laurent_comp (?C Q)(?C P)-laurent_comp (?C P)(?C Q)=id"
   by (rule ramified_cut_aut_exact_pair[OF l P Q exact])
 have Pupper: "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p\<le>?VP"
   using ramified_weight_deg_upper[where l=l and T="?C P" and rho=rho and sigma=sigma]
     by (simp only: Pw)
 have Qupper: "\<And>p. p\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma p\<le>?VQ"
   using ramified_weight_deg_upper[where l=l and T="?C Q" and rho=rho and sigma=sigma]
     by (simp only: Qw)
 obtain t BP BQ where early: "t<(of_nat l* of_int(rho+sigma)::rat)"
 and Pfirst:
   "\<forall>p\<in>ramified_pbw_support l (?C P). of_int(ramified_weight l rho sigma p)-t* of_nat(snd p)\<le> of_int ?VP-t* of_nat(snd E)"
 and Qfirst:
   "\<forall>q\<in>ramified_pbw_support l (?C Q). of_int(ramified_weight l rho sigma q)-t* of_nat(snd q)\<le> of_int ?VQ-t* of_nat(snd F)"
 and BP: "BP\<in>ramified_pbw_support l (?C P)" and BPlow: "snd BP<snd E"
 and BPtie: "of_int(ramified_weight l rho sigma BP)-t* of_nat(snd BP)= of_int ?VP-t* of_nat(snd E)"
 and BQ: "BQ\<in>ramified_pbw_support l (?C Q)" and BQlow: "snd BQ<snd F"
 and BQtie: "of_int(ramified_weight l rho sigma BQ)-t* of_nat(snd BQ)= of_int ?VQ-t* of_nat(snd F)"
   using ramified_full_root_cut_exists_common_early_slope[OF l rho div sum P Q Pnz Qnz exact fullP fullQ E F Egrade Fgrade Eorder Forder parallel]
     by blast
 have Pu:
   "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> of_int(ramified_weight l rho sigma p)-t* of_nat(snd p)\<le> of_int ?VP-t* of_nat(snd E)"
   using Pfirst by blast
 have Qu:
   "\<And>q. q\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> of_int(ramified_weight l rho sigma q)-t* of_nat(snd q)\<le> of_int ?VQ-t* of_nat(snd F)"
   using Qfirst by blast
 obtain r s where direction: "is_direction r s" and rpos: "0<r"
 and Etop: "ramified_weight l r s E=ramified_weight_deg l r s (?C P)"
 and Ftop: "ramified_weight l r s F=ramified_weight_deg l r s (?C Q)"
 and BPtop: "ramified_weight l r s BP=ramified_weight_deg l r s (?C P)"
 and BQtop: "ramified_weight l r s BQ=ramified_weight_deg l r s (?C Q)"
   using ramified_common_rational_tilt_primitive_face[OF l rho PC QC early EP FQ BP BQ Et Ft Pu Qu BPtie BQtie]
     by blast
 show ?thesis
   by (intro exI[of _ r] exI[of _ s])
      (use direction rpos Etop Ftop BP BPlow BPtop BQ BQlow BQtop in blast)
qed

lemma ramified_full_root_cut_exists_strict_lower_common_face:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and fullP:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
 and fullQ:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
 and E:
   "E=(ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P)),degree(ramified_top_face_polynomial l rho sigma P))"
 and F:
   "F=(ramified_pbw_top_laurent l Q(degree(ramified_top_face_polynomial l rho sigma Q)),degree(ramified_top_face_polynomial l rho sigma Q))"
 and Egrade: "fst E-int l*int(snd E)<0" and Fgrade: "fst F-int l*int(snd F)<0"
 and Eorder: "2\<le>snd E" and Forder: "2\<le>snd F" and parallel: "int(snd E)*fst F=int(snd F)*fst E"
 shows "\<exists>r s::int. is_direction r s \<and> 0<r \<and> rho*s<r*sigma \<and>
   ramified_weight l r s E=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   ramified_weight l r s F=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   (\<exists>BP\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). snd BP<snd E \<and> ramified_weight l r s BP=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)) \<and>
   (\<exists>BQ\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). snd BQ<snd F \<and> ramified_weight l r s BQ=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q))"
proof -
 let ?C="ramified_cut_aut l rho sigma c"
 let ?VP="ramified_weight_deg l rho sigma P" let ?VQ="ramified_weight_deg l rho sigma Q"
 have PC: "?C P\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l P])
 have QC: "?C Q\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l Q])
 note Ps = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l P rho div sum Pnz fullP]
 note Qs = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l Q rho div sum Qnz fullQ]
 have EP: "E\<in>ramified_pbw_support l (?C P)" and Et: "ramified_weight l rho sigma E=?VP"
 and Estart: "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p=?VP \<Longrightarrow> snd E\<le>snd p"
   using Ps by (auto simp only: E fst_conv snd_conv split_beta prod.collapse)
 have FQ: "F\<in>ramified_pbw_support l (?C Q)" and Ft: "ramified_weight l rho sigma F=?VQ"
 and Fstart: "\<And>p. p\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma p=?VQ \<Longrightarrow> snd F\<le>snd p"
   using Qs by (auto simp only: F fst_conv snd_conv split_beta prod.collapse)
 have Pw: "ramified_weight_deg l rho sigma (?C P)=?VP"
   by (rule ramified_cut_aut_weight_deg_eq[OF l P rho div sum Pnz])
 have Qw: "ramified_weight_deg l rho sigma (?C Q)=?VQ"
   by (rule ramified_cut_aut_weight_deg_eq[OF l Q rho div sum Qnz])
 have cutexact: "laurent_comp (?C Q)(?C P)-laurent_comp (?C P)(?C Q)=id"
   by (rule ramified_cut_aut_exact_pair[OF l P Q exact])
 have Pupper: "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p\<le>?VP"
   using ramified_weight_deg_upper[where l=l and T="?C P" and rho=rho and sigma=sigma]
     by (simp only: Pw)
 have Qupper: "\<And>p. p\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma p\<le>?VQ"
   using ramified_weight_deg_upper[where l=l and T="?C Q" and rho=rho and sigma=sigma]
     by (simp only: Qw)
 obtain r s BP BQ where direction: "is_direction r s" and rpos: "0<r"
 and Etop: "ramified_weight l r s E=ramified_weight_deg l r s (?C P)"
 and Ftop: "ramified_weight l r s F=ramified_weight_deg l r s (?C Q)"
 and BP: "BP\<in>ramified_pbw_support l (?C P)" and BPlow: "snd BP<snd E"
 and BPtop: "ramified_weight l r s BP=ramified_weight_deg l r s (?C P)"
 and BQ: "BQ\<in>ramified_pbw_support l (?C Q)" and BQlow: "snd BQ<snd F"
 and BQtop: "ramified_weight l r s BQ=ramified_weight_deg l r s (?C Q)"
   using ramified_full_root_cut_exists_primitive_common_face[OF l rho div sum P Q Pnz Qnz exact fullP fullQ E F Egrade Fgrade Eorder Forder parallel]
     by blast
 have topold: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma (?C P)"
   by (simp only: Pw Et)
 have start:
   "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p=ramified_weight_deg l rho sigma (?C P) \<Longrightarrow> snd E\<le>snd p"
   by (simp only: Pw; rule Estart)
 have tie: "ramified_weight l r s BP=ramified_weight l r s E" using BPtop Etop by simp
 have strict: "rho*s<r*sigma"
   by (rule ramified_old_face_min_order_new_tie_strict_decrease[OF l rpos PC BP topold start BPlow tie])
 show ?thesis
   by (intro exI[of _ r] exI[of _ s])
      (use direction rpos strict Etop Ftop BP BPlow BPtop BQ BQlow BQtop in blast)
qed

section \<open>Ramified Normalized Corner Geometry\<close>

lemma ramified_normalized_corner_pair_geometry:
 fixes l d n h::nat
 assumes d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h"
 and E: "E=(int d*(int l*int h-1),d*h)" and F: "F=(int n*(int l*int h-1),n*h)"
 shows "fst E-int l*int(snd E)<0 \<and> fst F-int l*int(snd F)<0 \<and>
   2\<le>snd E \<and> 2\<le>snd F \<and> int(snd E)*fst F=int(snd F)*fst E"
proof -
 have eg: "fst E-int l*int(snd E)=-int d"
   by (simp only: E fst_conv snd_conv of_nat_mult; Groebner_Basis.algebra)
 have fg: "fst F-int l*int(snd F)=-int n"
   by (simp only: F fst_conv snd_conv of_nat_mult; Groebner_Basis.algebra)
 have ep: "fst E-int l*int(snd E)<0" using d by (simp only: eg; simp)
 have fp: "fst F-int l*int(snd F)<0" using n by (simp only: fg; simp)
 have eo: "2\<le>snd E"
 proof -
   have "1*2\<le>d*h" by (rule mult_le_mono) (use d h in auto)
   then show ?thesis by (simp only: E snd_conv mult_1_left)
 qed
 have fo: "2\<le>snd F"
 proof -
   have "1*2\<le>n*h" by (rule mult_le_mono) (use n h in auto)
   then show ?thesis by (simp only: F snd_conv mult_1_left)
 qed
 have par: "int(snd E)*fst F=int(snd F)*fst E"
   by (simp only: E F fst_conv snd_conv of_nat_mult; Groebner_Basis.algebra)
 show ?thesis using ep fp eo fo par by blast
qed

lemma ramified_normalized_corner_full_root_cut_lower_face:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and fullP:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
 and fullQ:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
 and E:
   "E=(ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P)),degree(ramified_top_face_polynomial l rho sigma P))"
 and F:
   "F=(ramified_pbw_top_laurent l Q(degree(ramified_top_face_polynomial l rho sigma Q)),degree(ramified_top_face_polynomial l rho sigma Q))"
 and d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and corner: "E=(int d*(int l*int h-1),d*h)"
 shows "\<exists>r s::int. is_direction r s \<and> 0<r \<and> rho*s<r*sigma \<and>
   ramified_weight l r s E=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   ramified_weight l r s F=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   (\<exists>BP\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). snd BP<snd E \<and> ramified_weight l r s BP=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)) \<and>
   (\<exists>BQ\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). snd BQ<snd F \<and> ramified_weight l r s BQ=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q))"
proof -
 let ?C="ramified_cut_aut l rho sigma c"
 note proportion = ramified_exact_pair_canonical_ends_proportional[OF l rho sum P Q Pnz Qnz exact Ppos Qpos threshold ratio]
 have x: "int n*fst E=int d*fst F" and y: "n*snd E=d*snd F"
   using proportion by (simp_all only: E F fst_conv snd_conv)
 have dpos: "0<d" using d by arith
 have cx: "fst E=int d*(int l*int h-1)" and cy: "snd E=d*h"
   by (simp_all only: corner fst_conv snd_conv)
 note mate = ramified_normalized_corner_proportion_mate_coordinates[OF dpos x y cx cy]
 have Fcorner: "F=(int n*(int l*int h-1),n*h)" using mate by (cases F) auto
 note geometry = ramified_normalized_corner_pair_geometry[OF d n h corner Fcorner]
 have eg: "fst E-int l*int(snd E)<0" and fg: "fst F-int l*int(snd F)<0"
 and eo: "2\<le>snd E" and fo: "2\<le>snd F" and parallel: "int(snd E)*fst F=int(snd F)*fst E"
   using geometry by auto
 show ?thesis
   by (rule ramified_full_root_cut_exists_strict_lower_common_face[OF l rho div sum P Q Pnz Qnz exact fullP fullQ E F eg fg eo fo parallel])
qed

section \<open>Ramified Normalized Corner Positive Weights\<close>

lemma ramified_exact_pair_normalized_top_corners_positive_ratio:
 fixes l d n h::nat
 assumes l: "0<l" and r: "0<r" and sum: "0<r+s"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and d: "0<d" and n: "0<n" and h: "0<h"
 and Ptop: "ramified_weight l r s (int d*(int l*int h-1),d*h)=ramified_weight_deg l r s P"
 and Qtop: "ramified_weight l r s (int n*(int l*int h-1),n*h)=ramified_weight_deg l r s Q"
 shows "0<ramified_weight_deg l r s P \<and> 0<ramified_weight_deg l r s Q \<and>
   ramified_weight_deg l r s Q*int d=ramified_weight_deg l r s P*int n"
proof -
 let ?E="(int d*(int l*int h-1),d*h)" let ?F="(int n*(int l*int h-1),n*h)"
 have order: "0<snd ?E" using d h by simp
 have parallel: "int(snd ?E)*fst ?F=int(snd ?F)*fst ?E"
   by (simp only: fst_conv snd_conv of_nat_mult; Groebner_Basis.algebra)
 have ratio: "int(snd ?E)*int n=int(snd ?F)*int d" by (simp add: mult_ac)
 show ?thesis
   by (rule ramified_exact_pair_parallel_top_weights_positive_ratio[OF l r sum P Q exact order parallel Ptop Qtop d n ratio])
qed

lemma ramified_normalized_corner_full_root_cut_positive_lower_face:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and fullP:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
 and fullQ:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
 and E:
   "E=(ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P)),degree(ramified_top_face_polynomial l rho sigma P))"
 and F:
   "F=(ramified_pbw_top_laurent l Q(degree(ramified_top_face_polynomial l rho sigma Q)),degree(ramified_top_face_polynomial l rho sigma Q))"
 and d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and corner: "E=(int d*(int l*int h-1),d*h)"
 shows "\<exists>r s::int. is_direction r s \<and> 0<r \<and> rho*s<r*sigma \<and>
   0<ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   0<ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q)*int d=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)*int n \<and>
   ramified_weight l r s E=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   ramified_weight l r s F=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   (\<exists>BP\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). snd BP<snd E \<and> ramified_weight l r s BP=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)) \<and>
   (\<exists>BQ\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). snd BQ<snd F \<and> ramified_weight l r s BQ=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q))"
proof -
 let ?C="ramified_cut_aut l rho sigma c"
 note proportion = ramified_exact_pair_canonical_ends_proportional[OF l rho sum P Q Pnz Qnz exact Ppos Qpos threshold ratio]
 have x: "int n*fst E=int d*fst F" and y: "n*snd E=d*snd F"
   using proportion by (simp_all only: E F fst_conv snd_conv)
 have dpos: "0<d" using d by arith
 have cx: "fst E=int d*(int l*int h-1)" and cy: "snd E=d*h"
   by (simp_all only: corner fst_conv snd_conv)
 note mate = ramified_normalized_corner_proportion_mate_coordinates[OF dpos x y cx cy]
 have Fcorner: "F=(int n*(int l*int h-1),n*h)" using mate by (cases F) auto
 obtain r s BP BQ where direction: "is_direction r s" and rpos: "0<r" and strict: "rho*s<r*sigma"
 and Etop: "ramified_weight l r s E=ramified_weight_deg l r s (?C P)"
 and Ftop: "ramified_weight l r s F=ramified_weight_deg l r s (?C Q)"
 and BP: "BP\<in>ramified_pbw_support l (?C P)" and BPlow: "snd BP<snd E"
 and BPtop: "ramified_weight l r s BP=ramified_weight_deg l r s (?C P)"
 and BQ: "BQ\<in>ramified_pbw_support l (?C Q)" and BQlow: "snd BQ<snd F"
 and BQtop: "ramified_weight l r s BQ=ramified_weight_deg l r s (?C Q)"
   using ramified_normalized_corner_full_root_cut_lower_face[OF l rho div sum P Q Pnz Qnz exact fullP fullQ E F d n h Ppos Qpos threshold ratio corner]
     by blast
 have PC: "?C P\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l P])
 have QC: "?C Q\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l Q])
 have cutexact: "laurent_comp (?C Q)(?C P)-laurent_comp (?C P)(?C Q)=id"
   by (rule ramified_cut_aut_exact_pair[OF l P Q exact])
 have newsum: "0<r+s" using direction by (simp add: is_direction_def)
 have npos: "0<n" and hpos: "0<h" using n h by auto
 have Pt: "ramified_weight l r s (int d*(int l*int h-1),d*h)=ramified_weight_deg l r s (?C P)"
   using Etop by (simp only: corner)
 have Qt: "ramified_weight l r s (int n*(int l*int h-1),n*h)=ramified_weight_deg l r s (?C Q)"
   using Ftop by (simp only: Fcorner)
 note positive = ramified_exact_pair_normalized_top_corners_positive_ratio[OF l rpos newsum PC QC cutexact dpos npos hpos Pt Qt]
 show ?thesis
   by (intro exI[of _ r] exI[of _ s])
      (use direction rpos strict positive Etop Ftop BP BPlow BPtop BQ BQlow BQtop in blast)
qed

section \<open>Ramified Corner Companion Lower Successor\<close>

lemma ramified_source_companion_normalized_corner_lower_successor:
 assumes l: "0<l" and rho: "0<rho" and direction: "is_direction rho sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and E:
   "E=(ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P)),degree(ramified_top_face_polynomial l rho sigma P))"
 and F:
   "F=(ramified_pbw_top_laurent l Q(degree(ramified_top_face_polynomial l rho sigma Q)),degree(ramified_top_face_polynomial l rho sigma Q))"
 and d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h" and cop: "coprime d n"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and corner: "E=(int d*(int l*int h-1),d*h)"
 and G: "G\<in>ramified_operator_algebra l" and Gnz: "G\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P G-laurent_comp G P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P G-laurent_comp G P)=ramified_top_face_polynomial l rho sigma P"
 and Gweight: "ramified_weight_deg l rho sigma G=int l*(rho+sigma)"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 shows "\<exists>c::complex. c\<noteq>0 \<and> rho dvd int l \<and> (\<exists>r::int. \<exists>s::int. is_direction r s \<and> 0<r \<and> rho*s<r*sigma \<and>
   0<ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   0<ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q)*int d=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)*int n \<and>
   ramified_weight l r s E=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P) \<and>
   ramified_weight l r s F=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q) \<and>
   (\<exists>BP\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P). snd BP<snd E \<and> ramified_weight l r s BP=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c P)) \<and>
   (\<exists>BQ\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c Q). snd BQ<snd F \<and> ramified_weight l r s BQ=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c Q)) \<and>
   (degree(ramified_top_face_polynomial l r s (ramified_cut_aut l rho sigma c P))=snd E \<and> ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c P)(snd E)=fst E) \<and>
   (degree(ramified_top_face_polynomial l r s (ramified_cut_aut l rho sigma c Q))=snd F \<and> ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c Q)(snd F)=fst F))"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have dpos: "0<d" and npos: "0<n" using d n by auto
 have Pdegree: "degree ?p=d*h"
   using arg_cong[where f=snd, OF E] arg_cong[where f=snd, OF corner] by simp
 have Pcoord: "ramified_pbw_top_laurent l P(d*h)=int d*(int l*int h-1)"
   using arg_cong[where f=fst, OF E] arg_cong[where f=fst, OF corner]
     by (simp only: Pdegree fst_conv)
 have nonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have ending:
   "rho*ramified_pbw_top_laurent l P(degree ?p)+int l*sigma*int(degree ?p)=ramified_weight_deg l rho sigma P"
   by (rule native_ramified_top_face_degree_weight[OF nonzero])
 have Ptop:
   "ramified_weight l rho sigma (int d*(int l*int h-1),d*h)=ramified_weight_deg l rho sigma P"
   using ending by (simp only: ramified_weight_def fst_conv snd_conv Pdegree Pcoord)
 have scaled:
   "int d*ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=int d*ramified_weight_deg l rho sigma Q"
 proof -
   have "int d*ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=
     ramified_weight l rho sigma (int d*(int l*int h-1),d*h)*int n"
     by (simp only: ramified_weight_def fst_conv snd_conv of_nat_mult; Groebner_Basis.algebra)
   also have "...=ramified_weight_deg l rho sigma P*int n" by (simp only: Ptop)
   also have "...=int d*ramified_weight_deg l rho sigma Q" using ratio by (simp only: mult.commute)
   finally show ?thesis .
 qed
 have dne: "int d\<noteq>0" using dpos by simp
 have Qtop:
   "ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=ramified_weight_deg l rho sigma Q"
   by (rule iffD1[OF mult_left_cancel[OF dne] scaled])
 obtain c where cnz: "c\<noteq>0" and div: "rho dvd int l"
 and threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 and fullP: "rootMultiplicity c ?p=degree ?p"
 and fullQ:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
   using ramified_normalized_corner_source_companion_full_root_certificate[OF l rho direction P Q G Pnz Qnz Gnz exact Ppos Qpos degree face Gweight dpos npos h cop ratio Pdegree Pcoord Qtop member distinct]
     by blast
 let ?C="ramified_cut_aut l rho sigma c"
 obtain r s BP BQ where direction': "is_direction r s" and rpos: "0<r" and strict: "rho*s<r*sigma"
 and positiveP: "0<ramified_weight_deg l r s (?C P)"
 and positiveQ: "0<ramified_weight_deg l r s (?C Q)"
 and ratio': "ramified_weight_deg l r s (?C Q)*int d=ramified_weight_deg l r s (?C P)*int n"
 and Etop: "ramified_weight l r s E=ramified_weight_deg l r s (?C P)"
 and Ftop: "ramified_weight l r s F=ramified_weight_deg l r s (?C Q)"
 and BP: "BP\<in>ramified_pbw_support l (?C P)" and BPlow: "snd BP<snd E"
 and BPtop: "ramified_weight l r s BP=ramified_weight_deg l r s (?C P)"
 and BQ: "BQ\<in>ramified_pbw_support l (?C Q)" and BQlow: "snd BQ<snd F"
 and BQtop: "ramified_weight l r s BQ=ramified_weight_deg l r s (?C Q)"
   using ramified_normalized_corner_full_root_cut_positive_lower_face[OF l rho div sum P Q Pnz Qnz exact fullP fullQ E F d n h Ppos Qpos threshold ratio corner]
     by blast
 have PC: "?C P\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l P])
 have QC: "?C Q\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l Q])
 note Ps = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l P rho div sum Pnz fullP]
 note Qs = ramified_full_degree_root_cut_preserves_canonical_endpoint[OF l Q rho div sum Qnz fullQ]
 have EP: "E\<in>ramified_pbw_support l (?C P)" and Eold:
   "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P" using Ps by (auto simp only: E)
 have FQ: "F\<in>ramified_pbw_support l (?C Q)" and Fold:
   "ramified_weight l rho sigma F=ramified_weight_deg l rho sigma Q" using Qs by (auto simp only: F)
 have Pw: "ramified_weight_deg l rho sigma (?C P)=ramified_weight_deg l rho sigma P"
   by (rule ramified_cut_aut_weight_deg_eq[OF l P rho div sum Pnz])
 have Qw: "ramified_weight_deg l rho sigma (?C Q)=ramified_weight_deg l rho sigma Q"
   by (rule ramified_cut_aut_weight_deg_eq[OF l Q rho div sum Qnz])
 have Pupper:
   "\<And>p. p\<in>ramified_pbw_support l (?C P) \<Longrightarrow> ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
   using ramified_weight_deg_upper[where l=l and T="?C P" and rho=rho and sigma=sigma]
     by (simp only: Pw Eold)
 have Qupper:
   "\<And>q. q\<in>ramified_pbw_support l (?C Q) \<Longrightarrow> ramified_weight l rho sigma q\<le>ramified_weight l rho sigma F"
   using ramified_weight_deg_upper[where l=l and T="?C Q" and rho=rho and sigma=sigma]
     by (simp only: Qw Fold)
 have endingP:
   "degree(ramified_top_face_polynomial l r s (?C P))=snd E \<and> ramified_pbw_top_laurent l (?C P)(snd E)=fst E"
   by (rule ramified_strict_lower_face_canonical_degree_at_preserved_point[OF l rpos strict PC EP Etop Pupper])
 have endingQ:
   "degree(ramified_top_face_polynomial l r s (?C Q))=snd F \<and> ramified_pbw_top_laurent l (?C Q)(snd F)=fst F"
   by (rule ramified_strict_lower_face_canonical_degree_at_preserved_point[OF l rpos strict QC FQ Ftop Qupper])
 show ?thesis by (intro exI[of _ c] conjI[OF cnz] conjI[OF div] exI[of _ r] exI[of _ s])
   (use direction' rpos strict positiveP positiveQ ratio' Etop Ftop BP BPlow BPtop BQ BQlow BQtop
       endingP endingQ in blast)
qed

section \<open>Finite Cut Corner State\<close>

text \<open>The explicit admissible-history conjunct represents the source's
list of admissible-cut subtypes. Source companions are actual generated
companions of the original exact polynomial pair, never state fields.\<close>

definition finite_cut_corner_state :: "nat \<Rightarrow> complex poly_operator \<Rightarrow> complex poly_operator \<Rightarrow>
 nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ramified_cut_data list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "finite_cut_corner_state l P Q n d h cuts rho sigma \<longleftrightarrow>
 admissible_ramified_history l cuts \<and> is_direction rho sigma \<and> 0<rho \<and> sigma\<le>0 \<and>
 0<ramified_weight_deg l rho sigma (finite_cut_image l cuts P) \<and>
 0<ramified_weight_deg l rho sigma (finite_cut_image l cuts Q) \<and>
 ramified_weight_deg l rho sigma (finite_cut_image l cuts Q)*int d=
   ramified_weight_deg l rho sigma (finite_cut_image l cuts P)*int n \<and>
 degree(ramified_top_face_polynomial l rho sigma (finite_cut_image l cuts P))=d*h \<and>
 degree(ramified_top_face_polynomial l rho sigma (finite_cut_image l cuts Q))=n*h \<and>
 ramified_pbw_top_laurent l (finite_cut_image l cuts P) (d*h)=int d*(int l*int h-1) \<and>
 ramified_pbw_top_laurent l (finite_cut_image l cuts Q) (n*h)=int n*(int l*int h-1) \<and>
 (\<exists>j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma (finite_cut_image l cuts P)).
   j\<noteq>degree(ramified_top_face_polynomial l rho sigma (finite_cut_image l cuts P)))"

lemma finiteCutCornerState_rho_dvd_index:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P-op_comp P Q=id"
 and d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h" and cop: "coprime d n"
 and state: "finite_cut_corner_state l P Q n d h cuts rho sigma"
 shows "rho dvd int l"
proof -
 let ?U="finite_cut_image l cuts P" let ?V="finite_cut_image l cuts Q"
 have history: "admissible_ramified_history l cuts" and direction: "is_direction rho sigma"
 and rho: "0<rho" and Upos: "0<ramified_weight_deg l rho sigma ?U"
 and Vpos: "0<ramified_weight_deg l rho sigma ?V"
 and ratio: "ramified_weight_deg l rho sigma ?V*int d=ramified_weight_deg l rho sigma ?U*int n"
 and Udegree: "degree(ramified_top_face_polynomial l rho sigma ?U)=d*h"
 and Vdegree: "degree(ramified_top_face_polynomial l rho sigma ?V)=n*h"
 and Ucoordinate: "ramified_pbw_top_laurent l ?U (d*h)=int d*(int l*int h-1)"
 and Vcoordinate: "ramified_pbw_top_laurent l ?V (n*h)=int n*(int l*int h-1)"
   using state unfolding finite_cut_corner_state_def by blast+
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have U: "?U\<in>ramified_operator_algebra l" and V: "?V\<in>ramified_operator_algebra l"
   by (rule finite_cut_image_carrier[OF l])+
 have comm: "laurent_comp ?V ?U-laurent_comp ?U ?V=id"
   by (rule finiteCutImage_bracket_one[OF l P Q exact])
 have Unz: "?U\<noteq>0" and Vnz: "?V\<noteq>0"
   using finite_cut_image_exact_pair_nonzero[OF l P Q exact] by blast+
 obtain G where G: "G\<in>ramified_operator_algebra l" and Gnz: "G\<noteq>0"
 and Gweight: "ramified_weight_deg l rho sigma G=int l*(rho+sigma)"
 and Gdegree:
   "ramified_weight_deg l rho sigma (laurent_comp ?U G-laurent_comp G ?U)=ramified_weight_deg l rho sigma ?U"
 and Gface:
   "ramified_top_face_polynomial l rho sigma (laurent_comp ?U G-laurent_comp G ?U)=ramified_top_face_polynomial l rho sigma ?U"
   using finite_cut_generated_homogeneous_companion_exists[where l=l and cuts=cuts and P=P and Q=Q and rho=rho and sigma=sigma]
     l history P Q exact rho sum Unz Upos by blast
 have face: "ramified_top_face_polynomial l rho sigma ?V\<noteq>0"
   by (rule ramified_top_face_polynomial_ne_zero[OF l V rho Vnz])
 have member: "degree(ramified_top_face_polynomial l rho sigma ?V)
   \<in>polynomial_support(ramified_top_face_polynomial l rho sigma ?V)"
   using face by (simp add: polynomial_support_def)
 have weight:
   "rho*ramified_pbw_top_laurent l ?V (n*h)+int l*sigma*int(n*h)=ramified_weight_deg l rho sigma ?V"
   using member by (simp only: ramified_top_face_polynomial_mem_support_iff Vdegree; blast)
 have Qtop:
   "ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=ramified_weight_deg l rho sigma ?V"
   using weight by (simp only: Vcoordinate ramified_weight_def fst_conv snd_conv)
 obtain j where j: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma ?U)"
 and other: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma ?U)"
   using state unfolding finite_cut_corner_state_def by blast
 have dp: "0<d" and np: "0<n" using d n by arith+
 show ?thesis
   using ramified_normalized_corner_source_companion_rho_dvd_index[
     where l=l and P="?U" and Q="?V" and F=G and rho=rho and sigma=sigma and n=n and d=d and h=h and j=j]
     l rho direction U V G Unz Vnz Gnz comm Upos Vpos Gdegree Gface Gweight
     dp np h cop ratio Udegree Ucoordinate Qtop j other by blast
qed

lemma finiteCutCornerState_lower_successor:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and exact: "op_comp Q P-op_comp P Q=id"
 and d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h" and cop: "coprime d n"
 and state: "finite_cut_corner_state l P Q n d h cuts rho sigma"
 shows "\<exists>a. admissible_ramified_cut l a \<and> cut_rho a=rho \<and> cut_sigma a=sigma \<and>
   (\<exists>r s. rho*s<r*sigma \<and> finite_cut_corner_state l P Q n d h (a#cuts) r s)"
proof -
 let ?U="finite_cut_image l cuts P" let ?V="finite_cut_image l cuts Q"
 let ?E="(int d*(int l*int h-1),d*h)" let ?F="(int n*(int l*int h-1),n*h)"
 have history: "admissible_ramified_history l cuts" and direction: "is_direction rho sigma"
 and rho: "0<rho" and sigma: "sigma\<le>0" and Upos: "0<ramified_weight_deg l rho sigma ?U"
 and Vpos: "0<ramified_weight_deg l rho sigma ?V"
 and ratio: "ramified_weight_deg l rho sigma ?V*int d=ramified_weight_deg l rho sigma ?U*int n"
 and Udegree: "degree(ramified_top_face_polynomial l rho sigma ?U)=d*h"
 and Vdegree: "degree(ramified_top_face_polynomial l rho sigma ?V)=n*h"
 and Ucoordinate: "ramified_pbw_top_laurent l ?U (d*h)=int d*(int l*int h-1)"
 and Vcoordinate: "ramified_pbw_top_laurent l ?V (n*h)=int n*(int l*int h-1)"
   using state unfolding finite_cut_corner_state_def by blast+
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have U: "?U\<in>ramified_operator_algebra l" and V: "?V\<in>ramified_operator_algebra l"
   by (rule finite_cut_image_carrier[OF l])+
 have comm: "laurent_comp ?V ?U-laurent_comp ?U ?V=id"
   by (rule finiteCutImage_bracket_one[OF l P Q exact])
 have Unz: "?U\<noteq>0" and Vnz: "?V\<noteq>0"
   using finite_cut_image_exact_pair_nonzero[OF l P Q exact] by blast+
 obtain G where G: "G\<in>ramified_operator_algebra l" and Gnz: "G\<noteq>0"
 and Gweight: "ramified_weight_deg l rho sigma G=int l*(rho+sigma)"
 and Gdegree:
   "ramified_weight_deg l rho sigma (laurent_comp ?U G-laurent_comp G ?U)=ramified_weight_deg l rho sigma ?U"
 and Gface:
   "ramified_top_face_polynomial l rho sigma (laurent_comp ?U G-laurent_comp G ?U)=ramified_top_face_polynomial l rho sigma ?U"
   using finite_cut_generated_homogeneous_companion_exists[where l=l and cuts=cuts and P=P and Q=Q and rho=rho and sigma=sigma]
     l history P Q exact rho sum Unz Upos by blast
 have E: "?E=(ramified_pbw_top_laurent l ?U (degree(ramified_top_face_polynomial l rho sigma ?U)),
   degree(ramified_top_face_polynomial l rho sigma ?U))" by (simp only: Udegree Ucoordinate)
 have F: "?F=(ramified_pbw_top_laurent l ?V (degree(ramified_top_face_polynomial l rho sigma ?V)),
   degree(ramified_top_face_polynomial l rho sigma ?V))" by (simp only: Vdegree Vcoordinate)
 obtain j where j: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma ?U)"
 and other: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma ?U)"
   using state unfolding finite_cut_corner_state_def by blast
 obtain c r s B where divides: "rho dvd int l" and newdir: "is_direction r s" and r: "0<r"
 and strict: "rho*s<r*sigma"
 and Upos': "0<ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?U)"
 and Vpos': "0<ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?V)"
 and ratio': "ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?V)*int d=
   ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?U)*int n"
 and B: "B\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c ?U)"
 and Blower: "snd B<d*h"
 and Btop: "ramified_weight l r s B=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?U)"
 and Udegree': "degree(ramified_top_face_polynomial l r s (ramified_cut_aut l rho sigma c ?U))=d*h"
 and Vdegree': "degree(ramified_top_face_polynomial l r s (ramified_cut_aut l rho sigma c ?V))=n*h"
 and Ucoordinate':
   "ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c ?U) (d*h)=int d*(int l*int h-1)"
 and Vcoordinate':
   "ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c ?V) (n*h)=int n*(int l*int h-1)"
   using ramified_source_companion_normalized_corner_lower_successor[where l=l and P="?U" and Q="?V" and G=G
     and rho=rho and sigma=sigma and E="?E" and F="?F" and n=n and d=d and h=h and j=j]
     l rho direction U V G Unz Vnz Gnz comm Gdegree Gface Gweight j other E F
     d n h cop Upos Vpos ratio by auto
 have nonpositive: "s\<le>0"
 proof (rule ccontr)
   assume "\<not>s\<le>0"
   then have sp: "0<s" by arith
   have pos: "0<rho*s" by (rule mult_pos_pos[OF rho sp])
   have neg: "r*sigma\<le>0" by (rule mult_nonneg_nonpos) (use r sigma in auto)
   show False using strict pos neg by arith
 qed
 let ?a="\<lparr>cut_rho=rho,cut_sigma=sigma,cut_root=c\<rparr>"
 have admissible: "admissible_ramified_cut l ?a"
   using rho divides sigma sum by (simp add: admissible_ramified_cut_def)
 have nextHistory: "admissible_ramified_history l (?a#cuts)"
   using history admissible by (simp add: admissible_ramified_history_def)
 have nextU: "finite_cut_image l (?a#cuts) P=ramified_cut_aut l rho sigma c ?U"
   by (simp add: finite_cut_image_cons)
 have nextV: "finite_cut_image l (?a#cuts) Q=ramified_cut_aut l rho sigma c ?V"
   by (simp add: finite_cut_image_cons)
 have upper: "\<forall>p\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c ?U).
   ramified_weight l r s p\<le>ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?U)"
   using ramified_weight_deg_upper by blast
 have data: "snd B\<in>Poly_Mapping.keys(ramified_pbw_coeffs l (ramified_cut_aut l rho sigma c ?U)) \<and>
   ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c ?U) (snd B)=fst B \<and>
   ramified_weight l r s (ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c ?U) (snd B),snd B)=
     ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?U)"
   by (rule ramified_face_point_top_laurent_at_order[OF r B Btop upper])
 have Bkey: "snd B\<in>Poly_Mapping.keys(ramified_pbw_coeffs l (ramified_cut_aut l rho sigma c ?U))"
   by (rule conjunct1[OF data])
 have Bweight: "r*ramified_pbw_top_laurent l (ramified_cut_aut l rho sigma c ?U) (snd B)+
   int l*s*int(snd B)=ramified_weight_deg l r s (ramified_cut_aut l rho sigma c ?U)"
   using conjunct2[OF conjunct2[OF data]] by (simp only: ramified_weight_def fst_conv snd_conv)
 have Bpoly:
   "snd B\<in>polynomial_support(ramified_top_face_polynomial l r s (ramified_cut_aut l rho sigma c ?U))"
   by (rule iffD2[OF ramified_top_face_polynomial_mem_support_iff])
     (rule conjI[OF Bkey Bweight])
 have genuine: "\<exists>j\<in>polynomial_support(ramified_top_face_polynomial l r s (finite_cut_image l (?a#cuts) P)).
   j\<noteq>degree(ramified_top_face_polynomial l r s (finite_cut_image l (?a#cuts) P))"
 proof -
   have member:
     "snd B\<in>polynomial_support(ramified_top_face_polynomial l r s (finite_cut_image l (?a#cuts) P))"
     using Bpoly by (simp only: nextU)
   have distinct:
     "snd B\<noteq>degree(ramified_top_face_polynomial l r s (finite_cut_image l (?a#cuts) P))"
     using Blower by (simp only: nextU Udegree'; arith)
   show ?thesis by (rule bexI[where x="snd B"]) (rule distinct, rule member)
 qed
 have successor_state: "finite_cut_corner_state l P Q n d h (?a#cuts) r s"
   using nextHistory newdir r nonpositive Upos' Vpos' ratio' Udegree' Vdegree' Ucoordinate'
     Vcoordinate' genuine
   by (simp only: finite_cut_corner_state_def nextU nextV; blast)
 have rho_eq: "cut_rho ?a=rho" and sigma_eq: "cut_sigma ?a=sigma" by simp_all
 have successor_exists: "\<exists>r s. rho*s<r*sigma \<and> finite_cut_corner_state l P Q n d h (?a#cuts) r s"
   by (rule exI[where x=r], rule exI[where x=s], rule conjI[OF strict successor_state])
 show ?thesis
   by (rule exI[where x="?a"], rule conjI[OF admissible],
       rule conjI[OF rho_eq], rule conjI[OF sigma_eq successor_exists])
qed

section \<open>Finite Cut Corner Descent\<close>

lemma finiteCutCornerState_impossible:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
 and Q: "Q\<in>weyl_algebra" and exact: "op_comp Q P-op_comp P Q=id"
 and d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h" and cop: "coprime d n"
 and state: "finite_cut_corner_state l P Q n d h cuts rho sigma"
 shows False
proof -
 let ?S="{v::int\<times>int. \<exists>cs. finite_cut_corner_state l P Q n d h cs (fst v) (snd v)}"
 have subset: "?S\<subseteq>corner_admissible_directions l"
 proof
   fix v assume "v\<in>?S"
   then obtain cs where st: "finite_cut_corner_state l P Q n d h cs (fst v) (snd v)" by blast
   have divides: "fst v dvd int l"
     by (rule finiteCutCornerState_rho_dvd_index[OF l P Q exact d n h cop st])
   show "v\<in>corner_admissible_directions l"
     using st divides
       unfolding finite_cut_corner_state_def corner_admissible_directions_def by blast
 qed
 have initial_member: "(rho,sigma)\<in>?S" using state by auto
 have nonempty: "?S\<noteq>{}" using initial_member by blast
 have successor: "\<And>v. v\<in>?S \<Longrightarrow> \<exists>w\<in>?S.
   of_int(snd w)/ of_int(fst w)<(of_int(snd v)/ of_int(fst v)::rat)"
 proof -
   fix v assume "v\<in>?S"
   then obtain cs where st: "finite_cut_corner_state l P Q n d h cs (fst v) (snd v)" by blast
   obtain a r s where strict: "fst v*s<r*snd v"
     and successor_state: "finite_cut_corner_state l P Q n d h (a#cs) r s"
     using finiteCutCornerState_lower_successor[OF l P Q exact d n h cop st] by blast
   have old_positive: "0<fst v" and new_positive: "0<r"
     using st successor_state unfolding finite_cut_corner_state_def by blast+
   have old_rat: "(0::rat)< of_int(fst v)" and new_rat: "(0::rat)< of_int r"
     using old_positive new_positive by simp_all
   have cross: "(of_int s::rat) * of_int(fst v)< of_int(snd v) * of_int r"
     using strict by (simp only: mult.commute of_int_mult [symmetric] of_int_less_iff)
   have slope: "(of_int s::rat)/ of_int r< of_int(snd v)/ of_int(fst v)"
   proof -
     have "(of_int s::rat)<(of_int(snd v)/ of_int(fst v)) * of_int r"
       using cross old_rat by (simp add: pos_less_divide_eq times_divide_eq_right mult.commute)
     then show ?thesis using new_rat by (simp only: pos_divide_less_eq)
   qed
   show "\<exists>w\<in>?S. of_int(snd w)/ of_int(fst w)<(of_int(snd v)/ of_int(fst v)::rat)"
     by (rule bexI[of _ "(r,s)"]) (use successor_state slope in auto)
 qed
 show False by (rule corner_no_total_lower_successor[OF l subset nonempty successor])
qed

end
