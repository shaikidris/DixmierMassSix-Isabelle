theory GGV_Corner_Degree_Exclusions
  imports Ramified_Normalized_Corner_Descent Polynomial_Cut_Common_Geometry
    Horizontal_Negative_Complex One_Sided_Global_Affine GGV_Minimal_Crossing
begin

text \<open>GGV cut-corner exclusion, small-crossing exclusion, and GGV degree-bound theorem.\<close>

section \<open>GGV Cut Corner Proved\<close>

lemma ggv_cut_corner_proved:
 fixes P Q::"complex poly_operator" and rho sigma::int and u v n d h::nat
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and rho: "0<rho" and sigma: "sigma\<le>0"
 and Pdir: "in_direction rho sigma P" and Qdir: "in_direction rho sigma Q"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and Pnd: "\<not>v_degree rho sigma P dvd v_degree rho sigma Q"
 and Qnd: "\<not>v_degree rho sigma Q dvd v_degree rho sigma P"
 and Pneg: "\<exists>e\<in>biv_support(leading_form rho sigma P). pair_grade e<0"
 and Qneg: "\<exists>e\<in>biv_support(leading_form rho sigma Q). pair_grade e<0"
 and point: "(u,v)\<in>biv_support(leading_form rho sigma P)"
 and maximum: "\<forall>e\<in>biv_support(leading_form rho sigma P). pair_grade e\<le>pair_grade(u,v)"
 and ratio: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n"
 and n: "1<n" and d: "1<d" and cop: "coprime n d" and h: "2\<le>h"
 shows "\<not>(((of_nat u+((of_nat v::rat)- of_nat(max_root_mult(cut_poly rho sigma P))) * of_int sigma/ of_int rho)/ of_nat d=
   of_nat h-1/ of_int rho) \<and> (of_nat(max_root_mult(cut_poly rho sigma P))::rat)/ of_nat d= of_nat h)"
proof
 assume corner: "((of_nat u+((of_nat v::rat)- of_nat(max_root_mult(cut_poly rho sigma P))) * of_int sigma/ of_int rho)/ of_nat d=
   of_nat h-1/ of_int rho) \<and> (of_nat(max_root_mult(cut_poly rho sigma P))::rat)/ of_nat d= of_nat h"
 let ?l="nat rho"
 have l: "0<?l" and index: "int ?l=rho" using rho by simp_all
 have divides: "rho dvd int ?l" by (simp only: index dvd_refl)
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and exact: "op_comp Q P-op_comp P Q=id"
   using pair unfolding is_counterexample_pair_def by blast+
 obtain c r s where newdir: "is_direction r s" and r: "0<r" and s: "s<0"
 and data: "let U=ramified_cut_aut ?l rho sigma c (polynomial_ramified_lift ?l P);
      V=ramified_cut_aut ?l rho sigma c (polynomial_ramified_lift ?l Q);
      N=rootMultiplicity c (cut_poly rho sigma Q);
      E=(int d*(int h*int ?l-1),d*h);
      F=((int ?l div rho)*v_degree rho sigma Q-ramified_cut_exponent ?l rho sigma*int N,N)
 in E\<in>ramified_pbw_support ?l U \<and> F\<in>ramified_pbw_support ?l V \<and>
    ramified_weight ?l r s E=ramified_weight_deg ?l r s U \<and>
    ramified_weight ?l r s F=ramified_weight_deg ?l r s V \<and>
    0<ramified_weight_deg ?l r s U \<and> 0<ramified_weight_deg ?l r s V \<and>
    ramified_weight_deg ?l r s V*int d=ramified_weight_deg ?l r s U*int n \<and>
    int ?l*(r+s)<ramified_weight_deg ?l r s U+ramified_weight_deg ?l r s V \<and>
    laurent_comp V U-laurent_comp U V=id \<and>
    (\<forall>p\<in>ramified_pbw_support ?l U. ramified_weight ?l r s p=ramified_weight_deg ?l r s U \<longrightarrow>
      fst E-int ?l*int(snd E)\<le>fst p-int ?l*int(snd p)) \<and>
    (\<forall>q\<in>ramified_pbw_support ?l V. ramified_weight ?l r s q=ramified_weight_deg ?l r s V \<longrightarrow>
      fst F-int ?l*int(snd F)\<le>fst q-int ?l*int(snd q)) \<and>
    (\<exists>BP\<in>ramified_pbw_support ?l U. snd BP<d*h \<and> ramified_weight ?l r s BP=ramified_weight_deg ?l r s U)"
   using counterexample_normalized_cut_corner_configuration[OF l pair direction rho sigma index Pdir Qdir threshold d n h ratio cop Pneg point corner]
   by (simp only: Let_def; blast)
 let ?U="ramified_cut_aut ?l rho sigma c (polynomial_ramified_lift ?l P)"
 let ?V="ramified_cut_aut ?l rho sigma c (polynomial_ramified_lift ?l Q)"
 let ?E="(int d*(int h*int ?l-1),d*h)"
 let ?F="((int ?l div rho)*v_degree rho sigma Q-ramified_cut_exponent ?l rho sigma*int(rootMultiplicity c (cut_poly rho sigma Q)),rootMultiplicity c (cut_poly rho sigma Q))"
 have U: "?U\<in>ramified_operator_algebra ?l" and V: "?V\<in>ramified_operator_algebra ?l"
   by (rule ramified_cut_aut_mem[OF l polynomial_ramified_lift_carrier])+
 have Esupport: "?E\<in>ramified_pbw_support ?l ?U" and Fsupport: "?F\<in>ramified_pbw_support ?l ?V"
 and Et: "ramified_weight ?l r s ?E=ramified_weight_deg ?l r s ?U"
 and Ft: "ramified_weight ?l r s ?F=ramified_weight_deg ?l r s ?V"
 and Upos: "0<ramified_weight_deg ?l r s ?U" and Vpos: "0<ramified_weight_deg ?l r s ?V"
 and newratio: "ramified_weight_deg ?l r s ?V*int d=ramified_weight_deg ?l r s ?U*int n"
 and strict: "int ?l*(r+s)<ramified_weight_deg ?l r s ?U+ramified_weight_deg ?l r s ?V"
 and comm: "laurent_comp ?V ?U-laurent_comp ?U ?V=id"
 and Emin: "\<And>p. p\<in>ramified_pbw_support ?l ?U \<Longrightarrow> ramified_weight ?l r s p=ramified_weight_deg ?l r s ?U \<Longrightarrow>
   fst ?E-int ?l*int(snd ?E)\<le>fst p-int ?l*int(snd p)"
 and Fmin: "\<And>q. q\<in>ramified_pbw_support ?l ?V \<Longrightarrow> ramified_weight ?l r s q=ramified_weight_deg ?l r s ?V \<Longrightarrow>
   fst ?F-int ?l*int(snd ?F)\<le>fst q-int ?l*int(snd q)"
   using data by (simp only: Let_def; blast)+
 have newsum: "0<r+s" using newdir by (simp add: is_direction_def)
 have Uend:
   "degree(ramified_top_face_polynomial ?l r s ?U)=snd ?E \<and> ramified_pbw_top_laurent ?l ?U (snd ?E)=fst ?E"
   by (rule ramified_min_grade_top_canonical_ending[OF l U r newsum Esupport Et Emin])
 have Vend:
   "degree(ramified_top_face_polynomial ?l r s ?V)=snd ?F \<and> ramified_pbw_top_laurent ?l ?V (snd ?F)=fst ?F"
   by (rule ramified_min_grade_top_canonical_ending[OF l V r newsum Fsupport Ft Fmin])
 have Ul: "laurent_linear ?U" and Vl: "laurent_linear ?V"
   using ramified_operator_algebra_linear[OF U] ramified_operator_algebra_linear[OF V] by blast+
 have one_nonzero: "(id::laurent_operator)\<noteq>0"
   by (intro notI) (drule fun_cong[where x="1::ramified_laurent"]; simp)
 have Unz: "?U\<noteq>0" and Vnz: "?V\<noteq>0" using comm Ul Vl one_nonzero
   by (auto simp: laurent_comp_zero_left laurent_comp_zero_right)
 have positive_threshold:
   "0<ramified_weight_deg ?l r s ?U+ramified_weight_deg ?l r s ?V-int ?l*(r+s)"
   using strict by arith
 have proportion: "int n*fst ?E=int d*fst ?F \<and> n*snd ?E=d*snd ?F"
   using ramified_exact_pair_canonical_ends_proportional[OF l r newsum U V Unz Vnz comm Upos Vpos positive_threshold newratio]
     Uend Vend by (simp only: fst_conv snd_conv; auto)
 have dp: "0<d" and d2: "2\<le>d" and n2: "2\<le>n" using d n by arith+
 have mate: "fst ?F=int n*(int ?l*int h-1) \<and> snd ?F=n*h"
   by (rule ramified_normalized_corner_proportion_mate_coordinates[OF dp])
     (use proportion in \<open>auto simp: mult.commute\<close>)
 let ?a="\<lparr>cut_rho=rho,cut_sigma=sigma,cut_root=c\<rparr>"
 have oldsum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have admissible: "admissible_ramified_cut ?l ?a"
   using rho divides sigma oldsum by (simp add: admissible_ramified_cut_def)
 have history: "admissible_ramified_history ?l [?a]"
   using admissible by (simp add: admissible_ramified_history_def)
 have imageU: "finite_cut_image ?l [?a] P=?U" and imageV: "finite_cut_image ?l [?a] Q=?V"
   by (simp_all add: finite_cut_image_def)
 obtain B where B: "B\<in>ramified_pbw_support ?l ?U" and lower: "snd B<d*h"
 and Bt: "ramified_weight ?l r s B=ramified_weight_deg ?l r s ?U"
   using data by (simp only: Let_def; blast)
 have upper: "\<forall>p\<in>ramified_pbw_support ?l ?U. ramified_weight ?l r s p\<le>ramified_weight_deg ?l r s ?U"
   using ramified_weight_deg_upper by blast
 have Bdata: "snd B\<in>Poly_Mapping.keys(ramified_pbw_coeffs ?l ?U) \<and>
   ramified_pbw_top_laurent ?l ?U (snd B)=fst B \<and>
   ramified_weight ?l r s (ramified_pbw_top_laurent ?l ?U (snd B),snd B)=ramified_weight_deg ?l r s ?U"
   by (rule ramified_face_point_top_laurent_at_order[OF r B Bt upper])
 have Bkey: "snd B\<in>Poly_Mapping.keys(ramified_pbw_coeffs ?l ?U)"
   by (rule conjunct1[OF Bdata])
 have Bweight:
   "r*ramified_pbw_top_laurent ?l ?U (snd B)+int ?l*s*int(snd B)=ramified_weight_deg ?l r s ?U"
   using conjunct2[OF conjunct2[OF Bdata]] by (simp only: ramified_weight_def fst_conv snd_conv)
 have Bpoly: "snd B\<in>polynomial_support(ramified_top_face_polynomial ?l r s ?U)"
   by (rule iffD2[OF ramified_top_face_polynomial_mem_support_iff])
     (rule conjI[OF Bkey Bweight])
 have genuine:
   "\<exists>j\<in>polynomial_support(ramified_top_face_polynomial ?l r s ?U). j\<noteq>degree(ramified_top_face_polynomial ?l r s ?U)"
   by (rule bexI[of _ "snd B"]) (use Bpoly lower Uend in auto)
 have Ffirst: "fst ?F=int n*(int ?l*int h-1)" and Fsecond: "snd ?F=n*h"
   using mate by blast+
 have Unormalized: "degree(ramified_top_face_polynomial ?l r s ?U)=d*h \<and>
   ramified_pbw_top_laurent ?l ?U (d*h)=int d*(int ?l*int h-1)"
   using Uend by (simp only: fst_conv snd_conv mult.commute)
 have Vnormalized: "degree(ramified_top_face_polynomial ?l r s ?V)=n*h \<and>
   ramified_pbw_top_laurent ?l ?V (n*h)=int n*(int ?l*int h-1)"
   using Vend by (simp only: Ffirst Fsecond)
 have s_nonpos: "s\<le>0" using s by arith
 have state: "finite_cut_corner_state ?l P Q n d h [?a] r s"
   using history newdir r s_nonpos Upos Vpos newratio Unormalized Vnormalized genuine
   by (simp only: finite_cut_corner_state_def imageU imageV; blast)
 have cop': "coprime d n" using cop by (simp only: coprime_commute)
 show False by (rule finiteCutCornerState_impossible[OF l P Q exact d2 n2 h cop' state])
qed

section \<open>Small Crossing Exclusion\<close>

lemma smallDegreeCrossing_impossible:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows False
proof -
 let ?L="ggv_left H" let ?M="ggv_right H" let ?R="ggv_root H"
 let ?rho="ggv_rho H" let ?s="ggv_s H" let ?d="ggv_d H" let ?n="ggv_n H"
 let ?u="ggv_u H" let ?v="ggv_v H" let ?r="ggv_r H" let ?t="ggv_t H" let ?h="ggv_h H"
 let ?w="ggv_weight H"
 have minimal: "is_degree_minimal_counterexample_pair ?L ?M"
 and rho: "0< ?rho" and s: "0< ?s" and direction: "is_direction(int ?rho)(-int ?s)"
 and Ldir: "in_direction(int ?rho)(-int ?s) ?L" and Mdir: "in_direction(int ?rho)(-int ?s) ?M"
 and d: "1< ?d" and n: "1< ?n" and cop: "coprime ?d ?n" and R: "?R\<noteq>0"
 and nu: "ggv_nu H\<noteq>0" and mu: "ggv_mu H\<noteq>0"
 and hom: "weighted_homogeneous(int ?rho)(-int ?s) ?w ?R"
 and Lface: "leading_form(int ?rho)(-int ?s) ?L=[:[:ggv_nu H:]:] * ?R ^ ?d"
 and Mface: "leading_form(int ?rho)(-int ?s) ?M=[:[:ggv_mu H:]:] * ?R ^ ?n"
 and Lweight: "v_degree(int ?rho)(-int ?s) ?L=int ?d * ?w"
 and endpt: "(?u,?v)\<in>biv_support ?R" and start: "(?r,?t)\<in>biv_support ?R"
 and maximum: "\<forall>e\<in>biv_support ?R. fst e\<le> ?u"
 and minimum: "\<forall>e\<in>biv_support ?R. ?r\<le>fst e"
 and startcross: "?t< ?r" and endcross: "?u< ?v"
 and h: "2\<le> ?h" and t: "?t\<le> ?h"
 and corner: "?rho * ?r+(?h- ?t) * ?s= ?rho * ?h-1"
 using data unfolding ggv_small_degree_crossing_data_def by blast+
 have pair: "is_counterexample_pair ?L ?M" using minimal
   unfolding is_degree_minimal_counterexample_pair_def by blast
 have L: "?L\<in>weyl_algebra" and M: "?M\<in>weyl_algebra"
   using pair unfolding is_counterexample_pair_def by blast+
 have strict: "?s< ?rho" using direction by (simp add: is_direction_def)
 have rhoZ: "0<int ?rho" and sZ: "0<int ?s" and sumZ: "0<int ?rho-int ?s"
   using rho s strict by simp_all
 have homogeneous: "\<And>e. e\<in>biv_support ?R \<Longrightarrow> pair_weight(int ?rho)(-int ?s)e= ?w"
  using hom unfolding weighted_homogeneous_def by blast
 have grade: "0<pair_grade(?r,?t)" using startcross by (simp add: pair_grade_def)
 have direction_sum: "0<int ?rho+(-int ?s)" using sumZ by simp
 have raw_lower: "int ?rho\<le>pair_weight(int ?rho)(-int ?s)(?r,?t)"
   by (rule positive_grade_weight_ge_rho[where rho="int ?rho" and sigma="-int ?s" and a="(?r,?t)", OF rhoZ direction_sum grade])
 have wge: "int ?rho\<le> ?w"
   using raw_lower by (simp only: homogeneous[OF start])
 have positive_w: "0< ?w" using wge rhoZ by arith
 have endpointsL: "(?d * ?u,?d * ?v)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L) \<and>
 (?d * ?r,?d * ?t)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L) \<and>
 (\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L). fst e\<le> ?d * ?u) \<and>
 (\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L). ?d * ?r\<le>fst e)"
  by (rule leadingFace_power_endpoint_pair[OF L R nu s homogeneous endpt start])
   (use maximum minimum Lface in auto)
 have endpointsM: "(?n * ?u,?n * ?v)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M) \<and>
 (?n * ?r,?n * ?t)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M) \<and>
 (\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M). fst e\<le> ?n * ?u) \<and>
 (\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M). ?n * ?r\<le>fst e)"
  by (rule leadingFace_power_endpoint_pair[OF M R mu s homogeneous endpt start])
   (use maximum minimum Mface in auto)
 have Mh:
   "weighted_homogeneous(int ?rho)(-int ?s)(v_degree(int ?rho)(-int ?s) ?M)(leading_form(int ?rho)(-int ?s) ?M)"
  unfolding leading_form_def by (rule weighted_component_homogeneous)
 have Mpoint: "(?n * ?u,?n * ?v)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M)"
   by (rule conjunct1[OF endpointsM])
 have Mall: "\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M).
   pair_weight(int ?rho)(-int ?s)e=v_degree(int ?rho)(-int ?s) ?M"
   using Mh by (simp only: weighted_homogeneous_def)
 have Mtop: "pair_weight(int ?rho)(-int ?s)(?n * ?u,?n * ?v)=v_degree(int ?rho)(-int ?s) ?M"
   by (rule bspec[OF Mall Mpoint])
 have Mscale: "pair_weight(int ?rho)(-int ?s)(?n * ?u,?n * ?v)=
   int ?n * pair_weight(int ?rho)(-int ?s)(?u,?v)"
   by (simp add: pair_weight_def algebra_simps)
 have Mscaled: "pair_weight(int ?rho)(-int ?s)(?n * ?u,?n * ?v)=int ?n * ?w"
   using Mscale by (simp only: homogeneous[OF endpt])
 have Mweight: "v_degree(int ?rho)(-int ?s) ?M=int ?n * ?w"
   by (rule trans[OF sym[OF Mtop] Mscaled])
 have d_positive: "0< ?d" using d by arith
 have n_positive: "0< ?n" using n by arith
 have dZ: "0<int ?d" using d_positive by simp
 have nZ: "0<int ?n" using n_positive by simp
 have Lproduct: "0<int ?d * ?w" by (rule mult_pos_pos[OF dZ positive_w])
 have Mproduct: "0<int ?n * ?w" by (rule mult_pos_pos[OF nZ positive_w])
 have Lpos: "0<v_degree(int ?rho)(-int ?s) ?L"
   by (simp only: Lweight; rule Lproduct)
 have Mpos: "0<v_degree(int ?rho)(-int ?s) ?M"
   by (simp only: Mweight; rule Mproduct)
 have ratio: "v_degree(int ?rho)(-int ?s) ?M * int ?d=v_degree(int ?rho)(-int ?s) ?L * int ?n"
  by (simp add: Lweight Mweight mult_ac)
 have coprev: "coprime ?n ?d" using cop by (simp add: coprime_commute)
 have neither: "\<not>v_degree(int ?rho)(-int ?s) ?L dvd v_degree(int ?rho)(-int ?s) ?M \<and>
 \<not>v_degree(int ?rho)(-int ?s) ?M dvd v_degree(int ?rho)(-int ?s) ?L"
  by (rule coprime_positive_weight_ratio_neither_dvd[OF Lpos Mpos n d coprev ratio])
 have w_nonnegative: "0\<le> ?w" using positive_w by arith
 have d_two_nat: "2\<le> ?d" using d by arith
 have n_two_nat: "2\<le> ?n" using n by arith
 have d_two: "(2::int)\<le>int ?d" using d_two_nat by simp
 have n_two: "(2::int)\<le>int ?n" using n_two_nat by simp
 have left_large: "2 * ?w\<le>int ?d * ?w"
   by (rule mult_right_mono[OF d_two w_nonnegative])
 have right_large: "2 * ?w\<le>int ?n * ?w"
   by (rule mult_right_mono[OF n_two w_nonnegative])
 have threshold: "int ?rho-int ?s<v_degree(int ?rho)(-int ?s) ?L+v_degree(int ?rho)(-int ?s) ?M"
  using left_large right_large wge rhoZ sZ by (simp only: Lweight Mweight; arith)
 have d_endpoint_order: "?d * ?u< ?d * ?v"
   by (rule mult_strict_left_mono[OF endcross d_positive])
 have n_endpoint_order: "?n * ?u< ?n * ?v"
   by (rule mult_strict_left_mono[OF endcross n_positive])
 have d_endpoint_cast: "int(?d * ?u)<int(?d * ?v)" using d_endpoint_order by simp
 have n_endpoint_cast: "int(?n * ?u)<int(?n * ?v)" using n_endpoint_order by simp
 have negL: "pair_grade(?d * ?u,?d * ?v)<0"
   using d_endpoint_cast by (simp only: pair_grade_def fst_conv snd_conv; arith)
 have negM: "pair_grade(?n * ?u,?n * ?v)<0"
   using n_endpoint_cast by (simp only: pair_grade_def fst_conv snd_conv; arith)
 have Lhom:
   "weighted_homogeneous(int ?rho)(-int ?s)(v_degree(int ?rho)(-int ?s) ?L)(leading_form(int ?rho)(-int ?s) ?L)"
  unfolding leading_form_def by (rule weighted_component_homogeneous)
 have Lall: "\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L).
   pair_weight(int ?rho)(-int ?s)e=v_degree(int ?rho)(-int ?s) ?L"
   using Lhom by (simp only: weighted_homogeneous_def)
 have maximal_grade:
   "\<forall>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L). pair_grade e\<le>pair_grade(?d * ?r,?d * ?t)"
 proof (intro ballI)
  fix e assume e: "e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L)"
  have base: "(?d * ?r,?d * ?t)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L)"
    using endpointsL by blast
  have lower: "?d * ?r\<le>fst e" using endpointsL e by blast
  have e_weight: "pair_weight(int ?rho)(-int ?s)e=v_degree(int ?rho)(-int ?s) ?L"
    by (rule bspec[OF Lall e])
  have base_weight: "pair_weight(int ?rho)(-int ?s)(?d * ?r,?d * ?t)=v_degree(int ?rho)(-int ?s) ?L"
    by (rule bspec[OF Lall base])
  have same_weight:
    "pair_weight(int ?rho)(-int ?s)e=pair_weight(int ?rho)(-int ?s)(?d * ?r,?d * ?t)"
    by (rule trans[OF e_weight sym[OF base_weight]])
  have equation: "int ?s * (pair_grade(?d * ?r,?d * ?t)-pair_grade e)=
   (int ?rho-int ?s) * (int(fst e)-int(?d * ?r))"
    using same_weight by (simp add: pair_weight_def pair_grade_def algebra_simps; arith)
  have factor_nonnegative: "0\<le>int ?rho-int ?s" using sumZ by arith
  have lower_whole_cast: "int(?d * ?r)\<le>int(fst e)"
    by (rule iffD2[OF of_nat_le_iff lower])
  have lower_cast: "int ?d * int ?r\<le>int(fst e)"
    using lower_whole_cast by (simp only: of_nat_mult)
  have difference_nonnegative: "0\<le>int(fst e)-int(?d * ?r)" using lower_whole_cast by arith
  have nonnegative: "0\<le>(int ?rho-int ?s) * (int(fst e)-int(?d * ?r))"
    by (rule mult_nonneg_nonneg[OF factor_nonnegative difference_nonnegative])
  have scaled_nonnegative: "0\<le>int ?s * (pair_grade(?d * ?r,?d * ?t)-pair_grade e)"
    by (simp only: equation; rule nonnegative)
  have scaled_comparison: "int ?s * 0\<le>int ?s * (pair_grade(?d * ?r,?d * ?t)-pair_grade e)"
    by (simp only: mult_zero_right; rule scaled_nonnegative)
  have "0\<le>pair_grade(?d * ?r,?d * ?t)-pair_grade e"
    by (rule iffD1[OF mult_le_cancel_left_pos[OF sZ] scaled_comparison])
  then show "pair_grade e\<le>pair_grade(?d * ?r,?d * ?t)" by arith
 qed
 have threshold_sum:
   "int ?rho+(-int ?s)<v_degree(int ?rho)(-int ?s) ?L+v_degree(int ?rho)(-int ?s) ?M"
   using threshold by (simp only: diff_conv_add_uminus)
 have sigma_nonpositive: "-int ?s\<le>0" by simp
 have left_nondivisible: "\<not>v_degree(int ?rho)(-int ?s) ?L dvd v_degree(int ?rho)(-int ?s) ?M"
   by (rule conjunct1[OF neither])
 have right_nondivisible: "\<not>v_degree(int ?rho)(-int ?s) ?M dvd v_degree(int ?rho)(-int ?s) ?L"
   by (rule conjunct2[OF neither])
 have left_end: "(?d * ?u,?d * ?v)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L)"
   by (rule conjunct1[OF endpointsL])
 have right_end: "(?n * ?u,?n * ?v)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M)"
   by (rule conjunct1[OF endpointsM])
 have left_start: "(?d * ?r,?d * ?t)\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L)"
   by (rule conjunct1[OF conjunct2[OF endpointsL]])
 have left_negative: "\<exists>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?L). pair_grade e<0"
   by (rule bexI[where x="(?d * ?u,?d * ?v)"], rule negL, rule left_end)
 have right_negative: "\<exists>e\<in>biv_support(leading_form(int ?rho)(-int ?s) ?M). pair_grade e<0"
   by (rule bexI[where x="(?n * ?u,?n * ?v)"], rule negM, rule right_end)
 have forbidden: "\<not>(((of_nat(?d * ?r)+((of_nat(?d * ?t)::rat)- of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))) * of_int(-int ?s)/ of_int(int ?rho))/ of_nat ?d=
 of_nat ?h-1/ of_int(int ?rho)) \<and> (of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))::rat)/ of_nat ?d= of_nat ?h)"
   by (rule ggv_cut_corner_proved[where P="?L" and Q="?M" and rho="int ?rho" and sigma="-int ?s"
     and u="?d * ?r" and v="?d * ?t" and n="?n" and d="?d" and h="?h",
     OF pair direction rhoZ sigma_nonpositive Ldir Mdir Lpos Mpos threshold_sum
       left_nondivisible right_nondivisible left_negative right_negative left_start maximal_grade ratio n d coprev h])
 have maxmult: "max_root_mult(cut_poly(int ?rho)(-int ?s) ?L)= ?d * ?h"
  by (rule smallDegreeCrossing_cutPoly_maxRootMult[OF data])
 have positive_product: "0< ?rho * ?h" using rho h by (intro mult_pos_pos) arith+
 have corner_nat: "?rho * ?r+(?h- ?t) * ?s+1= ?rho * ?h" using corner positive_product by arith
 have corner_rat:
   "(of_nat ?rho::rat) * of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s+1= of_nat ?rho * of_nat ?h"
 proof -
  have "(of_nat ?rho::rat) * of_nat ?r+ of_nat(?h- ?t) * of_nat ?s+1= of_nat ?rho * of_nat ?h"
   using arg_cong[OF corner_nat, where f="\<lambda>x::nat. of_nat x::rat"] by simp
  then show ?thesis using t by (simp add: of_nat_diff)
 qed
 have rho_nonzero: "(of_nat ?rho::rat)\<noteq>0" using rho by simp
 have d_nonzero: "(of_nat ?d::rat)\<noteq>0" using d by simp
 have corner_rearranged: "(of_nat ?rho::rat) * of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s=
   of_nat ?rho * of_nat ?h-1" using corner_rat by arith
 have scalar_coordinate: "(of_nat ?r::rat)+(of_nat ?h- of_nat ?t) * of_nat ?s/ of_nat ?rho=
   of_nat ?h-1/ of_nat ?rho"
 proof -
   have expanded: "((of_nat ?rho * of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s)::rat)/ of_nat ?rho=
     of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s/ of_nat ?rho"
     by (simp only: add_divide_distrib times_divide_eq_left[symmetric] divide_self[OF rho_nonzero]
         mult_1_left)
   have reduced: "((of_nat ?rho * of_nat ?h-1)::rat)/ of_nat ?rho= of_nat ?h-1/ of_nat ?rho"
     by (simp only: diff_divide_distrib times_divide_eq_left[symmetric] divide_self[OF rho_nonzero]
         mult_1_left)
   have transport: "((of_nat ?rho * of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s)::rat)/ of_nat ?rho=
     (of_nat ?rho * of_nat ?h-1)/ of_nat ?rho"
     by (simp only: corner_rearranged)
   show ?thesis by (rule trans[OF sym[OF expanded] trans[OF transport reduced]])
 qed
 have numerator: "(of_nat ?d * of_nat ?r+(of_nat ?d * of_nat ?t- of_nat ?d * of_nat ?h) * (- of_nat ?s)/ of_nat ?rho::rat)=
   of_nat ?d * (of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s/ of_nat ?rho)"
   by (simp only: divide_inverse algebra_simps mult_minus_left mult_minus_right left_minus
       right_minus add_0_left add_0_right)
 have cancellation: "(of_nat ?d * (of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s/ of_nat ?rho)::rat)/ of_nat ?d=
   of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s/ of_nat ?rho"
   by (simp only: times_divide_eq_left[symmetric] divide_self[OF d_nonzero] mult_1_left)
 have cast_coordinate: "((of_nat(?d * ?r)+((of_nat(?d * ?t)::rat)- of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))) * of_int(-int ?s)/ of_int(int ?rho))/ of_nat ?d=
   (of_nat ?d * of_nat ?r+(of_nat ?d * of_nat ?t- of_nat ?d * of_nat ?h) * (- of_nat ?s)/ of_nat ?rho)/ of_nat ?d)"
   by (simp only: maxmult of_nat_mult of_int_minus of_int_of_nat_eq)
 have divided_numerator: "((of_nat ?d * of_nat ?r+(of_nat ?d * of_nat ?t- of_nat ?d * of_nat ?h) * (- of_nat ?s)/ of_nat ?rho)::rat)/ of_nat ?d=
   (of_nat ?d * (of_nat ?r+(of_nat ?h- of_nat ?t) * of_nat ?s/ of_nat ?rho))/ of_nat ?d"
   by (rule arg_cong[where f="\<lambda>z::rat. z/ of_nat ?d", OF numerator])
 have first_coordinate: "((of_nat(?d * ?r)+((of_nat(?d * ?t)::rat)- of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))) * of_int(-int ?s)/ of_int(int ?rho))/ of_nat ?d=
   of_nat ?h-1/ of_int(int ?rho))"
   using trans[OF cast_coordinate trans[OF divided_numerator trans[OF cancellation scalar_coordinate]]]
   by (simp only: of_int_of_nat_eq)
 have second_coordinate:
   "(of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))::rat)/ of_nat ?d= of_nat ?h"
   by (simp only: maxmult of_nat_mult times_divide_eq_left[symmetric] divide_self[OF d_nonzero]
       mult_1_left)
 have coordinates: "((of_nat(?d * ?r)+((of_nat(?d * ?t)::rat)- of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))) * of_int(-int ?s)/ of_int(int ?rho))/ of_nat ?d=
 of_nat ?h-1/ of_int(int ?rho)) \<and> (of_nat(max_root_mult(cut_poly(int ?rho)(-int ?s) ?L))::rat)/ of_nat ?d= of_nat ?h"
   by (rule conjI[OF first_coordinate second_coordinate])
 show False using forbidden coordinates by blast
qed

section \<open>GGV Degree Bound Proved\<close>

lemma degreeMinimal_degree_bound_proved:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "15 < gcd(total_degree P)(total_degree Q)"
proof (rule ccontr)
 assume "\<not>15 < gcd(total_degree P)(total_degree Q)"
 then have small: "gcd(total_degree P)(total_degree Q)\<le>15" by arith
 obtain H where data: "ggv_small_degree_crossing_data P Q H"
  using degreeMinimal_small_degree_crossing_data[where P = P and Q = Q, OF minimal small] by blast
 show False by (rule smallDegreeCrossing_impossible[where P = P and Q = Q and H = H, OF data])
qed

lemma ggv_degree_bound_proved:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "15 < gcd(total_degree P)(total_degree Q)"
proof (rule degreeBound_of_minimalPair_bound[where P = P and Q = Q])
 show "\<And>R S. is_degree_minimal_counterexample_pair R S \<Longrightarrow>
   15 < gcd(total_degree R)(total_degree S)"
   by (rule degreeMinimal_degree_bound_proved)
 show "is_counterexample_pair P Q" by (rule pair)
qed

end
