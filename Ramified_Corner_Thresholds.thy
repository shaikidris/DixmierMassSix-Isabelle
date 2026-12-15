theory Ramified_Corner_Thresholds
  imports Ramified_Cut_History Ramified_Slope_Alignment Ramified_Companion_Budget
begin

text \<open>Ramified leading Poisson constants, normalized corner thresholds, first endpoint
proportions, linear/parallel companion full roots, and diagonal cut certificates.\<close>

section \<open>Ramified Leading Poisson Constant\<close>

lemma ramified_exact_pair_top_face_bracket_eq_one_of_threshold_zero:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "laurent_comp P Q-laurent_comp Q P=id"
    "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)=0"
  shows "([:of_int (ramified_weight_deg l rho sigma Q)/(of_nat l* of_int rho):]*
      (pderiv (ramified_top_face_polynomial l rho sigma P)*ramified_top_face_polynomial l rho sigma Q)-
      [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l* of_int rho):]*
      (ramified_top_face_polynomial l rho sigma P*pderiv (ramified_top_face_polynomial l rho sigma Q)))=1"
proof (rule poly_eqI)
  fix j
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma Q"
  let ?A = "ramified_weight_deg l rho sigma P"
  let ?D = "ramified_weight_deg l rho sigma Q"
  let ?den = "of_nat l* of_int rho::complex"
  let ?H = "[:of_int ?D/?den:]*(pderiv ?f*?g)-[:of_int ?A/?den:]*(?f*pderiv ?g)"
  show "coeff ?H j=coeff (1::complex poly) j"
  proof (cases "j=0")
    case True
    have weight: "ramified_weight l rho sigma (0,0)=?A+?D-int l*(rho+sigma)"
      using assms(9) by (simp add: ramified_weight_def)
    note coefficient = ramified_commutator_first_face_polynomial_bracket[OF assms(1,2,3,4,5,6,7) weight]
    show ?thesis using coefficient
      by (simp add: True assms(8) ramified_pbw_coeffs_one_coeff_at_origin[OF assms(1)])
  next
    case False
    have zero: "coeff ?H j=0"
    proof (rule ccontr)
    assume nonzero: "coeff ?H j\<noteq>0"
    let ?F = "\<lambda>n m. if n+m=j+1 then (of_int ?D/?den* of_nat n- of_int ?A/?den* of_nat m)*coeff ?f n*coeff ?g m else 0"
    have sum_nonzero: "(\<Sum>n\<in>polynomial_support ?f. \<Sum>m\<in>polynomial_support ?g. ?F n m)\<noteq>0"
      using nonzero by (simp only: polynomial_derivative_bracket_coeff_support_pairs; simp)
    obtain n where n: "n\<in>polynomial_support ?f"
      and inner: "(\<Sum>m\<in>polynomial_support ?g. ?F n m)\<noteq>0"
      using sum_nonzero by (rule sum.not_neutral_contains_not_neutral)
    obtain m where m: "m\<in>polynomial_support ?g" and term_nonzero: "?F n m\<noteq>0"
      using inner by (rule sum.not_neutral_contains_not_neutral)
    have first: "n+m=j+1" using term_nonzero by (cases "n+m=j+1") auto
    let ?B = "ramified_pbw_top_laurent l P n"
    let ?C = "ramified_pbw_top_laurent l Q m"
    let ?v = "?B+?C-int l"
    have topP: "rho*?B+int l*sigma*int n=?A"
      using n by (simp add: ramified_top_face_polynomial_mem_support_iff)
    have topQ: "rho*?C+int l*sigma*int m=?D"
      using m by (simp add: ramified_top_face_polynomial_mem_support_iff)
    have cast: "int n+int m=int j+1" using first by presburger
    have castmul: "int l*sigma*(int n+int m)=int l*sigma*(int j+1)" by (simp only: cast)
    have weight: "ramified_weight l rho sigma (?v,j)=?A+?D-int l*(rho+sigma)"
      using topP topQ castmul unfolding ramified_weight_def by (simp add: algebra_simps; arith)
    note coefficient = ramified_commutator_first_face_polynomial_bracket[OF assms(1,2,3,4,5,6,7) weight]
    have raw:
      "Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l (laurent_comp P Q-laurent_comp Q P))j)?v\<noteq>0"
      using coefficient nonzero by simp
    have origin: "j=0 \<and> ?v=0"
      using ramified_exact_pair_coeff_nonzero_iff_origin[OF assms(1,4,5,8)] raw by simp
    show False using origin False by blast
    qed
    show ?thesis using False zero by simp
  qed
qed

lemma ramified_exact_pair_threshold_zero_has_top_order_zero:
 assumes "0<l" "0<rho" "0<rho+sigma"
   "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
   "P\<noteq>0" "Q\<noteq>0" "laurent_comp P Q-laurent_comp Q P=id"
   "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)=0"
 shows "0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P) \<or>
   0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma Q)"
proof (rule ccontr)
 assume none: "\<not>(0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P) \<or>
   0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma Q))"
 have pzero: "poly(ramified_top_face_polynomial l rho sigma P)0=0"
 and qzero: "poly(ramified_top_face_polynomial l rho sigma Q)0=0"
   using none by (simp_all add: polynomial_support_def poly_0_coeff_0)
 note equation = ramified_exact_pair_top_face_bracket_eq_one_of_threshold_zero[OF assms]
 have "(0::complex)=1"
   using arg_cong[where f="\<lambda>p. poly p 0", OF equation]
   by (simp add: pzero qzero)
 then show False by simp
qed

section \<open>Ramified Normalized Corner Threshold\<close>

lemma ramified_positive_order_zero_face_weight_ge_rho:
 assumes l: "0<l" and rho: "0<rho" and P: "P\<in>ramified_operator_algebra l"
 and positive: "0<ramified_weight_deg l rho sigma P"
 and zero: "0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 shows "rho\<le>ramified_weight_deg l rho sigma P"
proof -
 have weight: "rho*ramified_pbw_top_laurent l P 0=ramified_weight_deg l rho sigma P"
   using zero by (simp add: ramified_top_face_polynomial_mem_support_iff)
 have coordinatepos: "0<ramified_pbw_top_laurent l P 0" using positive rho
   by (simp only: weight[symmetric] zero_less_mult_iff; arith)
 have coordinate: "1\<le>ramified_pbw_top_laurent l P 0" using coordinatepos by arith
 have "rho*1\<le>rho*ramified_pbw_top_laurent l P 0"
   by (rule mult_left_mono[OF coordinate]) (use rho in arith)
 then show ?thesis by (simp only: mult_1_right weight)
qed

lemma ramified_exact_pair_normalized_corners_positive_threshold:
 fixes d n h::nat
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and d: "0<d" and n: "0<n" and h: "2\<le>h"
 and Apos: "0<ramified_weight_deg l rho sigma P"
 and Dpos: "0<ramified_weight_deg l rho sigma Q"
 and Ptop:
   "ramified_weight l rho sigma (int d*(int l*int h-1),d*h)=ramified_weight_deg l rho sigma P"
 and Qtop:
   "ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=ramified_weight_deg l rho sigma Q"
 shows "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
proof -
 let ?A="ramified_weight_deg l rho sigma P"
 let ?D="ramified_weight_deg l rho sigma Q"
 let ?w="int l*int h*(rho+sigma)-rho"
 have A: "?A=int d*?w" using Ptop
   by (simp only: ramified_weight_def fst_conv snd_conv of_nat_mult; simp only: algebra_simps;
       linarith)
 have D: "?D=int n*?w" using Qtop
   by (simp only: ramified_weight_def fst_conv snd_conv of_nat_mult; simp only: algebra_simps;
       linarith)
 have dZ: "1\<le>int d" using d by simp
 have nZ: "1\<le>int n" using n by simp
 have hZ: "2\<le>int h" using h by simp
 have wpos: "0<?w" using dZ Apos by (simp only: A zero_less_mult_iff; arith)
 have wA: "?w\<le>?A"
 proof -
   have "1*?w\<le>int d*?w" by (rule mult_right_mono[OF dZ]) (use wpos in arith)
   then show ?thesis by (simp only: mult_1_left A)
 qed
 have wD: "?w\<le>?D"
 proof -
   have "1*?w\<le>int n*?w" by (rule mult_right_mono[OF nZ]) (use wpos in arith)
   then show ?thesis by (simp only: mult_1_left D)
 qed
 have lower: "int l*(rho+sigma)\<le>?D+?A"
   by (rule ramified_exact_pair_weightDeg_sum_lower[OF l rho sum Q P exact])
 show ?thesis
 proof (rule ccontr)
   assume bad: "\<not>0<?A+?D-int l*(rho+sigma)"
   have threshold: "?D+?A-int l*(rho+sigma)=0" using bad lower by arith
   have scaledthreshold: "int h*(?D+?A-int l*(rho+sigma))=int h*0" by (rule arg_cong[OF threshold])
   have relation: "rho=int h*(?A+?D)-?w" using scaledthreshold
     by (simp only: algebra_simps; linarith)
   have total: "0<?A+?D" using Apos Dpos by arith
   have large: "2*(?A+?D)\<le>int h*(?A+?D)"
     by (rule mult_right_mono[OF hZ]) (use total in arith)
   have lowerA: "2*(?A+?D)-?D\<le>rho"
   proof -
     have "2*(?A+?D)-?D\<le>int h*(?A+?D)-?w" by (rule diff_mono[OF large wD])
     also have "...=rho" by (rule relation[symmetric])
     finally show ?thesis .
   qed
   have lowerD: "2*(?A+?D)-?A\<le>rho"
   proof -
     have "2*(?A+?D)-?A\<le>int h*(?A+?D)-?w" by (rule diff_mono[OF large wA])
     also have "...=rho" by (rule relation[symmetric])
     finally show ?thesis .
   qed
   have expandedA: "2*(?A+?D)-?D=?A+?A+?D" by Groebner_Basis.algebra
   have normalizedA: "?A+?A+?D\<le>rho" using lowerA by (simp only: expandedA)
   have expandedD: "2*(?A+?D)-?A=?D+?D+?A" by Groebner_Basis.algebra
   have normalizedD: "?D+?D+?A\<le>rho" using lowerD by (simp only: expandedD)
   have Arho: "?A<rho" using normalizedA Apos Dpos by arith
   have Drho: "?D<rho" using normalizedD Apos Dpos by arith
   have starts: "0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma Q) \<or>
     0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
     by (rule ramified_exact_pair_threshold_zero_has_top_order_zero[OF l rho sum Q P Qnz Pnz exact threshold])
   then show False
   proof
     assume "0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma Q)"
     then have "rho\<le>?D" by (rule ramified_positive_order_zero_face_weight_ge_rho[OF l rho Q Dpos])
     then show False using Drho by arith
   next
     assume "0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
     then have "rho\<le>?A" by (rule ramified_positive_order_zero_face_weight_ge_rho[OF l rho P Apos])
     then show False using Arho by arith
   qed
 qed
qed

section \<open>Ramified First Endpoint Proportion\<close>

lemma ramified_first_endpoint_zero_rootMultiplicity:
 assumes l: "0<l" and rho: "0<rho" and P: "P\<in>ramified_operator_algebra l" and Pnz: "P\<noteq>0"
 and member: "p\<in>ramified_pbw_support l P"
 and top: "ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P"
 and minimum: "\<And>q. q\<in>ramified_pbw_support l P \<Longrightarrow>
   ramified_weight l rho sigma q=ramified_weight_deg l rho sigma P \<Longrightarrow> snd p\<le>snd q"
 shows "rootMultiplicity 0 (ramified_top_face_polynomial l rho sigma P)=snd p"
proof -
 let ?f="ramified_top_face_polynomial l rho sigma P"
 have nonzero: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have coefficient: "coeff ?f (snd p)\<noteq>0"
 proof -
   have point: "(fst p,snd p)\<in>ramified_pbw_support l P" using member by simp
   have weight: "ramified_weight l rho sigma (fst p,snd p)=ramified_weight_deg l rho sigma P"
     using top by simp
   show ?thesis using point ramified_top_face_coeff_of_weight[OF l P rho weight]
     by (simp only: ramified_pbw_support_mem_iff[OF l P] not_False_eq_True)
 qed
 have lower: "coeff ?f j=0" if less: "j<snd p" for j
 proof (rule ccontr)
   assume "coeff ?f j\<noteq>0"
   then have support: "j\<in>polynomial_support ?f"
     by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
   have index: "j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
   and weight:
     "rho*ramified_pbw_top_laurent l P j+int l*sigma*int j=ramified_weight_deg l rho sigma P"
     using support by (simp_all add: ramified_top_face_polynomial_mem_support_iff)
   have point: "(ramified_pbw_top_laurent l P j,j)\<in>ramified_pbw_support l P"
     by (rule ramified_pbw_top_laurent_support[OF index])
   have top:
     "ramified_weight l rho sigma (ramified_pbw_top_laurent l P j,j)=ramified_weight_deg l rho sigma P"
     using weight by (simp only: ramified_weight_def fst_conv snd_conv)
   have "snd p\<le>j" using minimum[OF point top] by simp
   then show False using less by arith
 qed
 have divides: "monom 1 (snd p) dvd ?f" using lower by (auto simp: monom_1_dvd_iff')
 have below: "snd p\<le>Polynomial.order 0 ?f" using divides by (simp only: monom_1_dvd_iff[OF nonzero])
 have above: "Polynomial.order 0 ?f\<le>snd p"
 proof (rule ccontr)
   assume "\<not>Polynomial.order 0 ?f\<le>snd p"
   then have less: "snd p<Polynomial.order 0 ?f" by arith
   have monomial: "monom 1 (Polynomial.order 0 ?f) dvd ?f"
     by (simp only: monom_1_dvd_iff[OF nonzero] le_refl)
   have "coeff ?f (snd p)=0" using monomial less by (simp add: monom_1_dvd_iff')
   then show False using coefficient by contradiction
 qed
 have equality: "Polynomial.order 0 ?f=snd p" using below above by arith
 show ?thesis by (simp only: rootMultiplicity_eq_order[OF nonzero] equality)
qed

lemma ramified_exact_pair_first_endpoints_proportional:
 fixes n d::nat
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 and pmem: "p\<in>ramified_pbw_support l P" and qmem: "q\<in>ramified_pbw_support l Q"
 and ptop: "ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P"
 and qtop: "ramified_weight l rho sigma q=ramified_weight_deg l rho sigma Q"
 and pmin:
   "\<And>a. a\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma a=ramified_weight_deg l rho sigma P \<Longrightarrow> snd p\<le>snd a"
 and qmin:
   "\<And>a. a\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l rho sigma a=ramified_weight_deg l rho sigma Q \<Longrightarrow> snd q\<le>snd a"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 shows "int n*fst p=int d*fst q \<and> n*snd p=d*snd q"
proof -
 let ?A="ramified_weight_deg l rho sigma P" let ?D="ramified_weight_deg l rho sigma Q"
 have pzero: "rootMultiplicity 0 (ramified_top_face_polynomial l rho sigma P)=snd p"
   by (rule ramified_first_endpoint_zero_rootMultiplicity[OF l rho P Pnz pmem ptop pmin])
 have qzero: "rootMultiplicity 0 (ramified_top_face_polynomial l rho sigma Q)=snd q"
   by (rule ramified_first_endpoint_zero_rootMultiplicity[OF l rho Q Qnz qmem qtop qmin])
 have swapped_threshold: "0<?D+?A-int l*(rho+sigma)" using threshold by arith
 note roots = ramified_exact_pair_top_face_rootMultiplicity_ratio[where a=0, OF l rho sum Q P Qnz Pnz exact Qpos Ppos swapped_threshold]
 have natural: "nat ?A*snd q=nat ?D*snd p" using roots by (simp only: pzero qzero)
 have castA: "int(nat ?A)=?A" using Ppos by simp
 have castD: "int(nat ?D)=?D" using Qpos by simp
 have integer: "?A*int(snd q)=?D*int(snd p)"
   using arg_cong[where f=int, OF natural] by (simp only: of_nat_mult castA castD)
 have multiplied_ratio: "(?D*int d)*int(snd p)=(?A*int n)*int(snd p)"
   by (rule arg_cong[OF ratio])
 have multiplied_roots: "(?A*int(snd q))*int d=(?D*int(snd p))*int d"
   by (rule arg_cong[OF integer])
 have yfactor: "?A*(int n*int(snd p))=?A*(int d*int(snd q))"
   using multiplied_ratio multiplied_roots by (simp only: algebra_simps; linarith)
 have Anz: "?A\<noteq>0" using Ppos by arith
 have yn: "int n*int(snd p)=int d*int(snd q)" by (rule iffD1[OF mult_left_cancel[OF Anz] yfactor])
 have weightp: "rho*fst p+int l*sigma*int(snd p)=?A" using ptop
   by (simp only: ramified_weight_def fst_conv snd_conv split_beta)
 have weightq: "rho*fst q+int l*sigma*int(snd q)=?D" using qtop
   by (simp only: ramified_weight_def fst_conv snd_conv split_beta)
 have wp: "int n*(rho*fst p+int l*sigma*int(snd p))=int n*?A" by (rule arg_cong[OF weightp])
 have wq: "int d*(rho*fst q+int l*sigma*int(snd q))=int d*?D" by (rule arg_cong[OF weightq])
 have wy: "int l*sigma*(int n*int(snd p))=int l*sigma*(int d*int(snd q))" by (rule arg_cong[OF yn])
 have xf: "rho*(int n*fst p)=rho*(int d*fst q)"
   using wp wq wy ratio by (simp only: algebra_simps; linarith)
 have rhonz: "rho\<noteq>0" using rho by arith
 have x: "int n*fst p=int d*fst q" by (rule iffD1[OF mult_left_cancel[OF rhonz] xf])
 have y: "n*snd p=d*snd q" using yn by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
 show ?thesis by (rule conjI[OF x y])
qed


lemma ramified_exact_pair_no_diagonal_start_of_source_leading_bracket:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and positive: "0<ramified_weight_deg l rho sigma P" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and member: "p\<in>ramified_pbw_support l P"
 and top: "ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P"
 and minimum:
   "\<And>q. q\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma q=ramified_weight_deg l rho sigma P \<Longrightarrow> snd p\<le>snd q"
 shows "fst p-int l*int(snd p)\<noteq>0"
proof
 assume diagonal: "fst p-int l*int(snd p)=0"
 have coordinate: "fst p=int l*int(snd p)" using diagonal by arith
 have order: "0<snd p"
 proof (rule ccontr)
   assume "\<not>0<snd p"
   then have zero: "snd p=0" by arith
   have "ramified_weight_deg l rho sigma P=0" using top
     by (simp add: ramified_weight_def coordinate zero split_beta)
   then show False using positive by arith
 qed
 have Pnz: "P\<noteq>0" using positive by (auto simp: ramified_pbw_zero_data(3)[OF l])
 have reconstruction: "p=(int l*int(snd p),snd p)"
   using prod.collapse[of p] by (simp only: coordinate)
 have point: "(int l*int(snd p),snd p)\<in>ramified_pbw_support l P"
   by (rule subst[where P="\<lambda>q. q\<in>ramified_pbw_support l P", OF reconstruction member])
 have weight:
   "ramified_weight l rho sigma (int l*int(snd p),snd p)=ramified_weight_deg l rho sigma P"
   by (rule trans[OF arg_cong[where f="ramified_weight l rho sigma", OF reconstruction[symmetric]] top])
 have low: "snd p\<le>j"
   if support: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)" for j
 proof -
   have index: "j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
   and endpoint_value:
     "rho*ramified_pbw_top_laurent l P j+int l*sigma*int j=ramified_weight_deg l rho sigma P"
     using support by (simp_all add: ramified_top_face_polynomial_mem_support_iff)
   have point: "(ramified_pbw_top_laurent l P j,j)\<in>ramified_pbw_support l P"
     by (rule ramified_pbw_top_laurent_support[OF index])
   have top:
     "ramified_weight l rho sigma (ramified_pbw_top_laurent l P j,j)=ramified_weight_deg l rho sigma P"
     using endpoint_value by (simp only: ramified_weight_def fst_conv snd_conv)
   show ?thesis using minimum[OF point top] by simp
 qed
 show False
   by (rule ramified_no_diagonal_start_of_source_leading_bracket[OF l rho sum P F Pnz Fnz degree face Fweight order point weight low])
qed

lemma ramified_corner_exists_positive_primitive_first_point:
 fixes n d h::nat
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 and Fnz: "F\<noteq>0" and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and pmem: "p\<in>ramified_pbw_support l P" and qmem: "q\<in>ramified_pbw_support l Q"
 and ptop: "ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P"
 and qtop: "ramified_weight l rho sigma q=ramified_weight_deg l rho sigma Q"
 and pmin:
   "\<And>a. a\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma a=ramified_weight_deg l rho sigma P \<Longrightarrow> snd p\<le>snd a"
 and qmin:
   "\<And>a. a\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l rho sigma a=ramified_weight_deg l rho sigma Q \<Longrightarrow> snd q\<le>snd a"
 and d: "0<d" and cop: "coprime d n"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and corner:
   "ramified_weight l rho sigma (int d*(int h*int l-1),d*h)=ramified_weight_deg l rho sigma P"
 and Bmem: "B\<in>ramified_pbw_support l P"
 and Btop: "ramified_weight l rho sigma B=ramified_weight_deg l rho sigma P"
 and Blower: "snd B<d*h"
 shows "\<exists>i::int. \<exists>j::nat. fst p=int d*i \<and> snd p=d*j \<and> 0<i-int l*int j \<and>
   rho*i+int l*sigma*int j=rho*(int l*int h-1)+int l*sigma*int h"
proof -
 have proportion: "int n*fst p=int d*fst q \<and> n*snd p=d*snd q"
   by (rule ramified_exact_pair_first_endpoints_proportional[OF l rho sum P Q Pnz Qnz exact Ppos Qpos threshold pmem qmem ptop qtop pmin qmin ratio])
 have propfirst: "int n*fst p=int d*fst q" and propsecond: "n*snd p=d*snd q"
   using proportion by auto
 have order: "snd p<d*h" using pmin[OF Bmem Btop] Blower by simp
 have order_cast: "int(snd p)<int(d*h)" using order by (simp only: of_nat_less_iff)
 have order_product: "int(snd p)<int d*int h" using order_cast by (simp only: of_nat_mult)
 have orderZ: "0<int d*int h-int(snd p)" using order_product by arith
 have right: "0<(int l*(rho+sigma))*(int d*int h-int(snd p))" using l sum orderZ by simp
 have relation: "rho*(fst p-int l*int(snd p)+int d)=(int l*(rho+sigma))*(int d*int h-int(snd p))"
   using ptop corner
     by (simp only: ramified_weight_def fst_conv snd_conv split_beta of_nat_mult;
         simp only: algebra_simps; linarith)
 have positivegap: "0<fst p-int l*int(snd p)+int d" using right rho
   by (simp only: relation[symmetric] zero_less_mult_iff; arith)
 have gap: "-int d<fst p-int l*int(snd p)" using positivegap by arith
 have nondiag: "fst p-int l*int(snd p)\<noteq>0"
   by (rule ramified_exact_pair_no_diagonal_start_of_source_leading_bracket[OF l rho sum P Q F exact Ppos Fnz degree face Fweight pmem ptop pmin])
 obtain i j where first: "fst p=int d*i" and second: "snd p=d*j" and grade: "0<i-int l*int j"
   using ramified_primitive_start_point_of_coprime_proportion[OF d cop propfirst propsecond gap nondiag]
     by blast
 have equal: "int d*(rho*i+int l*sigma*int j)=int d*(rho*(int l*int h-1)+int l*sigma*int h)"
   using ptop corner
     by (simp only: ramified_weight_def fst_conv snd_conv split_beta first second of_nat_mult;
         simp only: algebra_simps; linarith)
 have dnz: "int d\<noteq>0" using d by simp
 have line: "rho*i+int l*sigma*int j=rho*(int l*int h-1)+int l*sigma*int h"
   by (rule iffD1[OF mult_left_cancel[OF dnz] equal])
 show ?thesis by (intro exI[of _ i] exI[of _ j]) (use first second grade line in auto)
qed

section \<open>Ramified Linear Companion Full Root\<close>

lemma native_polynomial_full_root_shape:
 fixes p::"complex poly"
 assumes p: "p\<noteq>0" and full: "rootMultiplicity c p=degree p"
 shows "p=[:lead_coeff p:]*[:-c,1:]^degree p"
proof -
 have order: "Polynomial.order c p=degree p" using full
   by (simp only: rootMultiplicity_eq_order[OF p])
 have divides: "[:-c,1:]^degree p dvd p" using order_1[where p=p and a=c] by (simp only: order)
 obtain q where shape: "p=[:-c,1:]^degree p*q" using divides by (auto simp: dvd_def)
 have qnz: "q\<noteq>0" using p shape by auto
 have base: "[:-c,1:]^degree p\<noteq>0" by simp
 have total: "degree p=degree p+degree q" using arg_cong[where f=degree, OF shape]
   by (simp only: degree_mult_eq[OF base qnz] degree_linear_power)
 have qdegree: "degree q=0" using total by arith
 obtain a where scalarshape: "q=[:a:]" using degree0_coeffs[OF qdegree] by blast
 have leading: "lead_coeff p=a" using arg_cong[where f=lead_coeff, OF shape]
   by (simp add: scalarshape lead_coeff_mult lead_coeff_power)
 have "p=[:-c,1:]^degree p*q" by (rule shape)
 also have "...=[:-c,1:]^degree p*[:a:]" by (simp only: scalarshape)
 also have "...=[:lead_coeff p:]*[:-c,1:]^degree p" by (simp only: leading mult.commute)
 finally show ?thesis .
qed

lemma ramified_linear_source_companion_maxRoot_eq_degree:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and linear: "degree(ramified_top_face_polynomial l rho sigma (-F))=1"
 shows "max_root_mult(ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 have count: "card(set_mset(proots ?p))\<le>1"
   using ramified_source_companion_top_face_root_count[OF l rho sum P F Pnz Fnz degree face Fweight]
     by (simp only: linear)
 have lower: "degree ?p\<le>max_root_mult ?p"
   using complex_polynomial_companion_root_budget[OF count] by simp
 have upper: "max_root_mult ?p\<le>degree ?p" by (rule max_root_mult_degree_bound)
 show ?thesis using lower upper by arith
qed

lemma ramified_linear_source_companion_face_eq_power:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and linear: "degree(ramified_top_face_polynomial l rho sigma (-F))=1"
 and positive: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 shows "\<exists>c. poly(ramified_top_face_polynomial l rho sigma P)c=0 \<and>
   ramified_top_face_polynomial l rho sigma P=[:lead_coeff(ramified_top_face_polynomial l rho sigma P):]*
     [:-c,1:]^degree(ramified_top_face_polynomial l rho sigma P)"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 have nonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have max: "max_root_mult ?p=degree ?p"
   by (rule ramified_linear_source_companion_maxRoot_eq_degree[OF l rho sum P F Pnz Fnz degree face Fweight linear])
 obtain c where root: "poly ?p c=0" and multiplicity: "rootMultiplicity c ?p=max_root_mult ?p"
   using native_complex_polynomial_max_root_exists[OF positive] by blast
 have shape: "?p=[:lead_coeff ?p:]*[:-c,1:]^degree ?p"
   by (rule native_polynomial_full_root_shape[OF nonzero]) (simp only: multiplicity max)
 show ?thesis by (intro exI[of _ c] conjI[OF root shape])
qed

lemma ramified_adjacent_face_first_coordinate_dvd_index:
 fixes l j::nat and rho sigma i i'::int
 assumes direction: "is_direction rho sigma"
 and weight: "rho*i+int l*sigma*int j=rho*i'+int l*sigma*int(j+1)"
 shows "rho dvd int l"
proof -
 have gcdN: "gcd(nat(abs rho))(nat(abs sigma))=1" using direction by (simp add: is_direction_def)
 have gcdZ: "gcd rho sigma=1" by (simp only: gcd_int_def gcdN of_nat_1)
 have cop: "coprime rho sigma" using gcdZ by (simp only: coprime_iff_gcd_eq_1)
 have identity: "sigma*int l=rho*(i-i')" using weight
   by (simp only: of_nat_add of_nat_1; simp only: algebra_simps; linarith)
 have divides: "rho dvd sigma*int l" unfolding dvd_def by (rule exI[of _ "i-i'"]) (rule identity)
 have commuted: "rho dvd int l*sigma" using divides by (simp only: mult.commute)
 show ?thesis by (rule iffD1[OF coprime_dvd_mult_left_iff[OF cop] commuted])
qed

lemma ramified_pure_power_face_root_ne_zero:
 assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 and shape: "ramified_top_face_polynomial l rho sigma P=
   [:lead_coeff(ramified_top_face_polynomial l rho sigma P):]*[:-c,1:]^degree(ramified_top_face_polynomial l rho sigma P)"
 shows "c\<noteq>0"
proof
 assume zero: "c=0"
 let ?p="ramified_top_face_polynomial l rho sigma P"
 have nonzero: "coeff ?p j\<noteq>0" using member
   by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
 have monomial: "[:0,1:]^degree ?p=monom 1 (degree ?p)" by (simp add: monom_altdef)
 note coefficient = arg_cong[where f="\<lambda>q. coeff q j", OF shape]
 have different: "degree ?p\<noteq>j" using distinct by (rule not_sym)
 have "coeff ?p j=0" using coefficient
   by (simp only: zero minus_zero monomial mult_pCons_left mult_zero_left pCons_0_0 add_0_right
       coeff_smult coeff_monom different if_False mult_zero_right)
 then show False using nonzero by contradiction
qed

lemma ramified_pure_power_face_rho_dvd_index:
 assumes l: "0<l" and direction: "is_direction rho sigma" and P: "P\<in>ramified_operator_algebra l"
 and cnz: "c\<noteq>0" and positive: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and shape: "ramified_top_face_polynomial l rho sigma P=
   [:lead_coeff(ramified_top_face_polynomial l rho sigma P):]*[:-c,1:]^degree(ramified_top_face_polynomial l rho sigma P)"
 shows "rho dvd int l"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 obtain k where degree: "degree ?p=Suc k" using positive by (cases "degree ?p") auto
 have nonzero: "?p\<noteq>0" using positive by auto
 have lead: "lead_coeff ?p\<noteq>0" using nonzero by simp
 have power: "coeff([:-c,1:]^Suc k)k= of_nat(Suc k)*(-c)"
   using coeff_linear_poly_power[of k "Suc k" "-c::complex" 1] by simp
 have penultimate: "coeff ?p k\<noteq>0"
 proof -
   have coeff: "coeff ?p k=lead_coeff ?p*(of_nat(Suc k)*(-c))"
     using arg_cong[where f="\<lambda>q. coeff q k", OF shape]
     by (simp only: degree mult_pCons_left mult_zero_left pCons_0_0 add_0_right coeff_smult power)
   have cast_nonzero: "(of_nat(Suc k)::complex)\<noteq>0" by (rule of_nat_neq_0)
   show ?thesis using cnz lead cast_nonzero
     by (simp only: coeff mult_eq_0_iff neg_equal_0_iff_equal; blast)
 qed
 have high: "coeff ?p (Suc k)\<noteq>0" using nonzero by (simp only: degree[symmetric]) simp
 have lowmember: "k\<in>polynomial_support ?p" using penultimate
   by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
 have lowtop:
   "rho*ramified_pbw_top_laurent l P k+int l*sigma*int k=ramified_weight_deg l rho sigma P"
   using lowmember by (simp only: ramified_top_face_polynomial_mem_support_iff; blast)
 have hightop:
   "rho*ramified_pbw_top_laurent l P (Suc k)+int l*sigma*int(Suc k)=ramified_weight_deg l rho sigma P"
   using native_ramified_top_face_degree_weight[OF nonzero] by (simp only: degree)
 have adjacent: "rho*ramified_pbw_top_laurent l P k+int l*sigma*int k=
   rho*ramified_pbw_top_laurent l P(Suc k)+int l*sigma*int(k+1)" using lowtop hightop by simp
 show ?thesis by (rule ramified_adjacent_face_first_coordinate_dvd_index[OF direction adjacent])
qed


lemma ramified_linear_source_companion_admissible_full_root:
 assumes l: "0<l" and rho: "0<rho" and direction: "is_direction rho sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and linear: "degree(ramified_top_face_polynomial l rho sigma (-F))=1"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 shows "rho dvd int l \<and> (\<exists>c::complex. c\<noteq>0 \<and>
   poly(ramified_top_face_polynomial l rho sigma P)c=0 \<and>
   rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P) \<and>
   ramified_top_face_polynomial l rho sigma P=[:lead_coeff(ramified_top_face_polynomial l rho sigma P):]*
     [:-c,1:]^degree(ramified_top_face_polynomial l rho sigma P))"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have coeff: "coeff ?p j\<noteq>0" using member
   by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
 have le: "j\<le>degree ?p" by (rule le_degree[OF coeff])
 have positive: "0<degree ?p" using le distinct by arith
 have nonzero: "?p\<noteq>0" using positive by auto
 have max: "max_root_mult ?p=degree ?p"
   by (rule ramified_linear_source_companion_maxRoot_eq_degree[OF l rho sum P F Pnz Fnz degree face Fweight linear])
 obtain c where root: "poly ?p c=0" and multiplicity: "rootMultiplicity c ?p=max_root_mult ?p"
   using native_complex_polynomial_max_root_exists[OF positive] by blast
 have full: "rootMultiplicity c ?p=degree ?p" by (simp only: multiplicity max)
 have shape: "?p=[:lead_coeff ?p:]*[:-c,1:]^degree ?p"
   by (rule native_polynomial_full_root_shape[OF nonzero full])
 have cnz: "c\<noteq>0" by (rule ramified_pure_power_face_root_ne_zero[OF l P member distinct shape])
 have divides: "rho dvd int l"
   by (rule ramified_pure_power_face_rho_dvd_index[OF l direction P cnz positive shape])
 show ?thesis by (intro conjI[OF divides] exI[of _ c]) (use cnz root full shape in auto)
qed

section \<open>Ramified Corner Companion Index\<close>

lemma ramified_normalized_corner_source_companion_rho_dvd_index:
 fixes n d h j::nat
 assumes l: "0<l" and rho: "0<rho" and direction: "is_direction rho sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and Fnz: "F\<noteq>0"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and d: "0<d" and n: "0<n" and h: "2\<le>h" and cop: "coprime d n"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and Pdegree: "degree(ramified_top_face_polynomial l rho sigma P)=d*h"
 and Pcoord: "ramified_pbw_top_laurent l P(d*h)=int d*(int l*int h-1)"
 and Qtop:
   "ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=ramified_weight_deg l rho sigma Q"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 shows "rho dvd int l"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?M="degree ?f" let ?v="ramified_pbw_top_laurent l (-F) ?M"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have Pnonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have ending:
   "rho*ramified_pbw_top_laurent l P(degree ?p)+int l*sigma*int(degree ?p)=ramified_weight_deg l rho sigma P"
   by (rule native_ramified_top_face_degree_weight[OF Pnonzero])
 have Ptop:
   "ramified_weight l rho sigma (int d*(int l*int h-1),d*h)=ramified_weight_deg l rho sigma P"
   using ending by (simp only: ramified_weight_def fst_conv snd_conv Pdegree Pcoord)
 have threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
   by (rule ramified_exact_pair_normalized_corners_positive_threshold[OF l rho sum P Q Pnz Qnz exact d n h Ppos Qpos Ptop Qtop])
 have hpos: "0<h" using h by arith
 have positive: "0<degree ?p" by (simp only: Pdegree) (rule mult_pos_pos[OF d hpos])
 have dichotomy: "(?M=1 \<and> ?v=int l) \<or>
   ramified_pbw_top_laurent l P(degree ?p)*int ?M=?v*int(degree ?p)"
   by (rule ramified_source_companion_canonical_endpoint_dichotomy[OF l rho sum P F Pnz Fnz degree face Fweight positive])
 then show ?thesis
 proof
   assume linear: "?M=1 \<and> ?v=int l"
   have Mone: "?M=1" using linear by blast
   show ?thesis
     using ramified_linear_source_companion_admissible_full_root[OF l rho direction P F Pnz Fnz degree face Fweight Mone member distinct]
       by blast
 next
   assume parallel: "ramified_pbw_top_laurent l P(degree ?p)*int ?M=?v*int(degree ?p)"
   obtain a where amem: "a\<in>ramified_pbw_support l P"
   and atop: "ramified_weight l rho sigma a=ramified_weight_deg l rho sigma P"
   and amin:
     "\<forall>b\<in>ramified_pbw_support l P. ramified_weight l rho sigma b=ramified_weight_deg l rho sigma P \<longrightarrow> snd a\<le>snd b"
     using ramified_exists_top_face_min_order_point[where sigma=sigma, OF l rho P Pnz] by blast
   obtain b where bmem: "b\<in>ramified_pbw_support l Q"
   and btop: "ramified_weight l rho sigma b=ramified_weight_deg l rho sigma Q"
   and bmin:
     "\<forall>a\<in>ramified_pbw_support l Q. ramified_weight l rho sigma a=ramified_weight_deg l rho sigma Q \<longrightarrow> snd b\<le>snd a"
     using ramified_exists_top_face_min_order_point[where sigma=sigma, OF l rho Q Qnz] by blast
   have minP:
     "\<And>b. b\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma b=ramified_weight_deg l rho sigma P \<Longrightarrow> snd a\<le>snd b"
     using amin by blast
   have minQ:
     "\<And>a. a\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l rho sigma a=ramified_weight_deg l rho sigma Q \<Longrightarrow> snd b\<le>snd a"
     using bmin by blast
   have jindex: "j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
   and jtop:
     "rho*ramified_pbw_top_laurent l P j+int l*sigma*int j=ramified_weight_deg l rho sigma P"
     using member by (simp_all add: ramified_top_face_polynomial_mem_support_iff)
   have jmem: "(ramified_pbw_top_laurent l P j,j)\<in>ramified_pbw_support l P"
     by (rule ramified_pbw_top_laurent_support[OF jindex])
   have jweight:
     "ramified_weight l rho sigma (ramified_pbw_top_laurent l P j,j)=ramified_weight_deg l rho sigma P"
     using jtop by (simp only: ramified_weight_def fst_conv snd_conv)
   have jle: "j\<le>degree ?p" using member by (auto simp: polynomial_support_def intro: le_degree)
   have jlt: "j<d*h" using jle distinct Pdegree by arith
   have corner:
     "ramified_weight l rho sigma (int d*(int h*int l-1),d*h)=ramified_weight_deg l rho sigma P"
     using Ptop by (simp only: mult.commute)
   have jlower: "snd(ramified_pbw_top_laurent l P j,j)<d*h" using jlt by (simp only: snd_conv)
   obtain i k where grade: "0<i-int l*int k"
   and point: "rho*i+int l*sigma*int k=rho*(int l*int h-1)+int l*sigma*int h"
     using ramified_corner_exists_positive_primitive_first_point[where p=a and q=b and B="(ramified_pbw_top_laurent l P j,j)" and n=n and d=d and h=h, OF l rho sum P Q F Pnz Qnz exact Ppos Qpos threshold Fnz Fweight degree face amem bmem atop btop minP minQ d cop ratio corner jmem jweight jlower]
       by blast
   have scaled: "int d*(?v*int h)=int d*(int ?M*(int l*int h-1))"
     using parallel by (simp only: Pdegree Pcoord of_nat_mult; simp only: algebra_simps; linarith)
   have dne: "int d\<noteq>0" using d by simp
   have primitive: "?v*int h=int ?M*(int l*int h-1)"
     by (rule iffD1[OF mult_left_cancel[OF dne] scaled])
   have Mpositive: "0<?M"
     by (rule ramified_source_companion_top_face_degree_pos[OF l rho sum P F Pnz Fnz degree face Fweight positive])
   have Fnonzero: "?f\<noteq>0" using Mpositive by auto
   have Ftop: "rho*?v+int l*sigma*int ?M=int l*(rho+sigma)"
     using native_ramified_top_face_degree_weight[OF Fnonzero]
       by (simp only: ramifiedWeightDeg_neg[OF l F] Fweight)
   have rigid: "?M=2 \<and> ?v=int l*2-1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l"
     by (rule ramified_corner_parallel_endpoint_rigid[OF l h direction rho primitive Ftop point grade])
   have equality: "rho=int l" using rigid by blast
   show ?thesis by (simp only: equality dvd_refl)
 qed
qed

section \<open>Ramified Companion Positive Threshold\<close>

lemma constant_derivative_bracket_maxRoot_le_one:
 fixes f g::"complex poly" and A B::complex
 assumes g: "g\<noteq>0" and bracket: "[:A:]*(pderiv f*g)-[:B:]*(f*pderiv g)=1"
 shows "max_root_mult g\<le>1"
proof -
 have bound: "count(proots g)c\<le>1" if member: "c\<in>set_mset(proots g)" for c
 proof (rule ccontr)
   assume bad: "\<not>count(proots g)c\<le>1"
   have root: "poly g c=0" using member g by simp
   have multiplicity: "1<Polynomial.order c g" using bad
     by (simp add: rootMultiplicity_eq_count_proots[symmetric] rootMultiplicity_eq_order[OF g])
   have derivative: "poly(pderiv g)c=0"
   proof (cases "pderiv g=0")
     case True
     show ?thesis by (simp only: True poly_0)
   next
     case False
     have order: "0<Polynomial.order c (pderiv g)"
       using order_pderiv[OF g root] multiplicity by arith
     show ?thesis using order_gt_0_iff[OF False] order by simp
   qed
   have "(0::complex)=1" using arg_cong[where f="\<lambda>p. poly p c", OF bracket]
     by (simp add: root derivative)
   then show False by simp
 qed
 show ?thesis unfolding max_root_mult_def
   by (rule Max.boundedI) (use bound in auto)
qed

lemma ramified_exact_pair_positive_threshold_of_source_companion_degree_gap:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and Fnz: "F\<noteq>0"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and gap:
   "degree(ramified_top_face_polynomial l rho sigma (-F))<degree(ramified_top_face_polynomial l rho sigma P)"
 shows "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
proof (rule ccontr)
 let ?p="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 assume bad: "\<not>0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 note lower = ramified_exact_pair_weightDeg_sum_lower[OF l rho sum Q P exact]
 have zero:
   "ramified_weight_deg l rho sigma Q+ramified_weight_deg l rho sigma P-int l*(rho+sigma)=0"
   using bad lower by arith
 note bracket = ramified_exact_pair_top_face_bracket_eq_one_of_threshold_zero[OF l rho sum Q P Qnz Pnz exact zero]
 have nonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have simple: "max_root_mult ?p\<le>1"
   by (rule constant_derivative_bracket_maxRoot_le_one[OF nonzero bracket])
 have count: "card(set_mset(proots ?p))\<le>degree ?f"
   by (rule ramified_source_companion_top_face_root_count[OF l rho sum P F Pnz Fnz degree face Fweight])
 have budget: "degree ?p\<le>degree ?f*max_root_mult ?p"
   by (rule complex_polynomial_companion_root_budget[OF count])
 have upper: "degree ?f*max_root_mult ?p\<le>degree ?f*1" by (rule mult_le_mono2[OF simple])
 show False using budget upper gap by arith
qed

section \<open>Ramified Diagonal Cut Certificate\<close>

lemma ramified_exact_pair_full_degree_root_mate_of_reverse_commutator:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
 and full:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
 shows "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
proof -
 have threshold':
   "0<ramified_weight_deg l rho sigma Q+ramified_weight_deg l rho sigma P-int l*(rho+sigma)"
   using threshold by arith
 note root = ramified_exact_pair_top_face_rootMultiplicity_ratio[where a=c, OF l rho sum Q P Qnz Pnz exact Qpos Ppos threshold']
 note degree = ramified_exact_pair_top_face_degree_ratio[OF l rho sum Q P Qnz Pnz exact Qpos Ppos threshold']
 have scaled: "nat(ramified_weight_deg l rho sigma P)*rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=
   nat(ramified_weight_deg l rho sigma P)*degree(ramified_top_face_polynomial l rho sigma Q)"
   using root degree by (simp only: full)
 have nz: "nat(ramified_weight_deg l rho sigma P)\<noteq>0" using Ppos by simp
 show ?thesis by (rule iffD1[OF mult_left_cancel[OF nz] scaled])
qed

lemma ramified_diagonal_companion_exact_pair_cut_certificate:
 assumes l: "0<l" and rho: "0<rho" and direction: "is_direction rho sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and Fnz: "F\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and linear: "degree(ramified_top_face_polynomial l rho sigma (-F))=1"
 and Pdegree: "2\<le>degree(ramified_top_face_polynomial l rho sigma P)"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 shows "rho dvd int l \<and>
   0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma) \<and>
   (\<exists>c::complex. c\<noteq>0 \<and> poly(ramified_top_face_polynomial l rho sigma P)c=0 \<and>
     rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P) \<and>
     rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q))"
proof -
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have gap:
   "degree(ramified_top_face_polynomial l rho sigma (-F))<degree(ramified_top_face_polynomial l rho sigma P)"
   using linear Pdegree by arith
 have threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
   by (rule ramified_exact_pair_positive_threshold_of_source_companion_degree_gap[OF l rho sum P Q F Pnz Qnz Fnz exact Ppos Qpos degree face Fweight gap])
 obtain c where divides: "rho dvd int l" and cnz: "c\<noteq>0"
 and root: "poly(ramified_top_face_polynomial l rho sigma P)c=0"
 and full:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P)"
   using ramified_linear_source_companion_admissible_full_root[OF l rho direction P F Pnz Fnz degree face Fweight linear member distinct]
     by blast
 have mate:
   "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
   by (rule ramified_exact_pair_full_degree_root_mate_of_reverse_commutator[OF l rho sum P Q Pnz Qnz exact Ppos Qpos threshold full])
 show ?thesis
   by (intro conjI[OF divides] conjI[OF threshold] exI[of _ c]) (use cnz root full mate in auto)
qed

section \<open>Ramified Corner Companion Cases\<close>

lemma ramified_normalized_corner_source_companion_endpoint_cases:
 fixes n d h j::nat
 assumes l: "0<l" and rho: "0<rho" and direction: "is_direction rho sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and Fnz: "F\<noteq>0"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and d: "0<d" and n: "0<n" and h: "2\<le>h" and cop: "coprime d n"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and Pdegree: "degree(ramified_top_face_polynomial l rho sigma P)=d*h"
 and Pcoord: "ramified_pbw_top_laurent l P(d*h)=int d*(int l*int h-1)"
 and Qtop:
   "ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=ramified_weight_deg l rho sigma Q"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 shows "(degree(ramified_top_face_polynomial l rho sigma (-F))=1 \<and> rho dvd int l) \<or>
   (degree(ramified_top_face_polynomial l rho sigma (-F))=2 \<and>
    ramified_pbw_top_laurent l (-F)2=int l*2-1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l \<and>
    0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P) \<and> ramified_pbw_top_laurent l P 0=int d)"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?M="degree ?f" let ?v="ramified_pbw_top_laurent l (-F) ?M"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have Pnonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have ending:
   "rho*ramified_pbw_top_laurent l P(degree ?p)+int l*sigma*int(degree ?p)=ramified_weight_deg l rho sigma P"
   by (rule native_ramified_top_face_degree_weight[OF Pnonzero])
 have Ptop:
   "ramified_weight l rho sigma (int d*(int l*int h-1),d*h)=ramified_weight_deg l rho sigma P"
   using ending by (simp only: ramified_weight_def fst_conv snd_conv Pdegree Pcoord)
 have threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
   by (rule ramified_exact_pair_normalized_corners_positive_threshold[OF l rho sum P Q Pnz Qnz exact d n h Ppos Qpos Ptop Qtop])
 have hpos: "0<h" using h by arith
 have positive: "0<degree ?p" by (simp only: Pdegree) (rule mult_pos_pos[OF d hpos])
 have dichotomy: "(?M=1 \<and> ?v=int l) \<or>
   ramified_pbw_top_laurent l P(degree ?p)*int ?M=?v*int(degree ?p)"
   by (rule ramified_source_companion_canonical_endpoint_dichotomy[OF l rho sum P F Pnz Fnz degree face Fweight positive])
 then show ?thesis
 proof
   assume linear: "?M=1 \<and> ?v=int l"
   have Mone: "?M=1" using linear by blast
   have divides: "rho dvd int l"
     using ramified_linear_source_companion_admissible_full_root[OF l rho direction P F Pnz Fnz degree face Fweight Mone member distinct]
       by blast
   show ?thesis by (intro disjI1 conjI[OF Mone divides])
 next
   assume parallel: "ramified_pbw_top_laurent l P(degree ?p)*int ?M=?v*int(degree ?p)"
   obtain a where amem: "a\<in>ramified_pbw_support l P"
   and atop: "ramified_weight l rho sigma a=ramified_weight_deg l rho sigma P"
   and amin:
     "\<forall>b\<in>ramified_pbw_support l P. ramified_weight l rho sigma b=ramified_weight_deg l rho sigma P \<longrightarrow> snd a\<le>snd b"
     using ramified_exists_top_face_min_order_point[where sigma=sigma, OF l rho P Pnz] by blast
   obtain b where bmem: "b\<in>ramified_pbw_support l Q"
   and btop: "ramified_weight l rho sigma b=ramified_weight_deg l rho sigma Q"
   and bmin:
     "\<forall>a\<in>ramified_pbw_support l Q. ramified_weight l rho sigma a=ramified_weight_deg l rho sigma Q \<longrightarrow> snd b\<le>snd a"
     using ramified_exists_top_face_min_order_point[where sigma=sigma, OF l rho Q Qnz] by blast
   have minP:
     "\<And>b. b\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma b=ramified_weight_deg l rho sigma P \<Longrightarrow> snd a\<le>snd b"
     using amin by blast
   have minQ:
     "\<And>a. a\<in>ramified_pbw_support l Q \<Longrightarrow> ramified_weight l rho sigma a=ramified_weight_deg l rho sigma Q \<Longrightarrow> snd b\<le>snd a"
     using bmin by blast
   have jindex: "j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
   and jtop:
     "rho*ramified_pbw_top_laurent l P j+int l*sigma*int j=ramified_weight_deg l rho sigma P"
     using member by (simp_all add: ramified_top_face_polynomial_mem_support_iff)
   have jmem: "(ramified_pbw_top_laurent l P j,j)\<in>ramified_pbw_support l P"
     by (rule ramified_pbw_top_laurent_support[OF jindex])
   have jweight:
     "ramified_weight l rho sigma (ramified_pbw_top_laurent l P j,j)=ramified_weight_deg l rho sigma P"
     using jtop by (simp only: ramified_weight_def fst_conv snd_conv)
   have jle: "j\<le>degree ?p" using member by (auto simp: polynomial_support_def intro: le_degree)
   have jlt: "j<d*h" using jle distinct Pdegree by arith
   have corner:
     "ramified_weight l rho sigma (int d*(int h*int l-1),d*h)=ramified_weight_deg l rho sigma P"
     using Ptop by (simp only: mult.commute)
   have jlower: "snd(ramified_pbw_top_laurent l P j,j)<d*h" using jlt by (simp only: snd_conv)
   obtain i k where afirst: "fst a=int d*i" and asecond: "snd a=d*k" and grade: "0<i-int l*int k"
   and point: "rho*i+int l*sigma*int k=rho*(int l*int h-1)+int l*sigma*int h"
     using ramified_corner_exists_positive_primitive_first_point[where p=a and q=b and B="(ramified_pbw_top_laurent l P j,j)" and n=n and d=d and h=h, OF l rho sum P Q F Pnz Qnz exact Ppos Qpos threshold Fnz Fweight degree face amem bmem atop btop minP minQ d cop ratio corner jmem jweight jlower]
       by blast
   have scaled: "int d*(?v*int h)=int d*(int ?M*(int l*int h-1))"
     using parallel by (simp only: Pdegree Pcoord of_nat_mult; simp only: algebra_simps; linarith)
   have dne: "int d\<noteq>0" using d by simp
   have primitive: "?v*int h=int ?M*(int l*int h-1)"
     by (rule iffD1[OF mult_left_cancel[OF dne] scaled])
   have Mpositive: "0<?M"
     by (rule ramified_source_companion_top_face_degree_pos[OF l rho sum P F Pnz Fnz degree face Fweight positive])
   have Fnonzero: "?f\<noteq>0" using Mpositive by auto
   have Ftop: "rho*?v+int l*sigma*int ?M=int l*(rho+sigma)"
     using native_ramified_top_face_degree_weight[OF Fnonzero]
       by (simp only: ramifiedWeightDeg_neg[OF l F] Fweight)
   have rigid: "?M=2 \<and> ?v=int l*2-1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l"
     by (rule ramified_corner_parallel_endpoint_rigid[OF l h direction rho primitive Ftop point grade])
   have rr: "rho=int l" and ss: "sigma=1-int l" and hh: "h=2" using rigid by auto
   have equation: "i+(1-int l)*int k=1"
   proof -
     have point_special: "int l*i+int l*(1-int l)*int k=
       int l*(int l*2-1)+int l*(1-int l)*2"
       using point by (simp only: rr ss hh of_nat_numeral)
     have left_shape: "int l*i+int l*(1-int l)*int k=int l*(i+(1-int l)*int k)"
       by Groebner_Basis.algebra
     have right_shape: "int l*(int l*2-1)+int l*(1-int l)*2=int l*1" by Groebner_Basis.algebra
     have scaledpoint: "int l*(i+(1-int l)*int k)=int l*1"
       using point_special by (simp only: left_shape right_shape)
     have lnz: "int l\<noteq>0" using l by simp
     show ?thesis by (rule iffD1[OF mult_left_cancel[OF lnz] scaledpoint])
   qed
   have kzero: "k=0" using equation grade by (simp only: algebra_simps; linarith)
   have ione: "i=1" using equation by (simp only: kzero of_nat_0 mult_0_right add_0_right)
   have firsta: "fst a=int d" by (simp only: afirst ione mult_1_right)
   have seconda: "snd a=0" by (simp only: asecond kzero mult_0_right)
   have upper:
     "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
     using ramified_weight_deg_upper by blast
   note data = ramified_face_point_top_laurent_at_order[OF rho amem atop upper]
   have coord: "ramified_pbw_top_laurent l P 0=int d"
     using data by (simp only: seconda firsta; blast)
   have key_at_a: "snd a\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
     by (rule conjunct1[OF data])
   have top_at_a: "ramified_weight l rho sigma
     (ramified_pbw_top_laurent l P (snd a),snd a)=ramified_weight_deg l rho sigma P"
     by (rule conjunct2[OF conjunct2[OF data]])
   have key_zero: "0\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
     using key_at_a by (simp only: seconda)
   have weight_zero: "rho*ramified_pbw_top_laurent l P 0+int l*sigma*int 0=
     ramified_weight_deg l rho sigma P"
     using top_at_a by (simp only: ramified_weight_def fst_conv snd_conv seconda)
   have zero: "0\<in>polynomial_support ?p"
     by (rule iffD2[OF ramified_top_face_polynomial_mem_support_iff])
       (rule conjI[OF key_zero weight_zero])
   show ?thesis by (rule disjI2) (use rigid zero coord in auto)

 qed
qed

section \<open>Ramified Parallel Companion Full Root\<close>

lemma ramified_parallel_corner_companion_full_root:
 fixes n d::nat
 assumes l: "0<l" and rho: "0<rho" and rhol: "rho=int l" and sumone: "rho+sigma=1"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and Fnz: "F\<noteq>0" and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and d: "0<d" and cop: "coprime d n"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and Pdegree: "degree(ramified_top_face_polynomial l rho sigma P)=2*d"
 and zero: "0\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and coord: "ramified_pbw_top_laurent l P 0=int d"
 shows "\<exists>c::complex. c\<noteq>0 \<and> poly(ramified_top_face_polynomial l rho sigma P)c=0 \<and>
   rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P) \<and>
   rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 let ?q="ramified_top_face_polynomial l rho sigma Q"
 let ?A="ramified_weight_deg l rho sigma P" let ?D="ramified_weight_deg l rho sigma Q"
 let ?k="ramified_cut_exponent l rho sigma"
 have div: "rho dvd int l" by (simp only: rhol dvd_refl)
 have sum: "0<rho+sigma" by (simp only: sumone zero_less_one)
 have weight: "?A=rho*int d" using zero
   by (simp add: ramified_top_face_polynomial_mem_support_iff coord)
 have dZ: "1\<le>int d" using d by simp
 have step_value: "int l*(rho+sigma)=int l" by (simp only: sumone mult_1_right)
 have step: "int l*(rho+sigma)=rho" by (rule trans[OF step_value rhol[symmetric]])
 have Arho: "rho\<le>?A"
 proof -
   have "rho*1\<le>rho*int d" by (rule mult_left_mono[OF dZ]) (use rho in arith)
   then show ?thesis by (simp only: weight mult_1_right)
 qed
 have threshold: "0<?A+?D-int l*(rho+sigma)" using Arho Qpos by (simp only: step; arith)
 have positive: "0<degree ?p" by (simp only: Pdegree) (use d in simp)
 have nonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 obtain c where root: "poly ?p c=0" and maximum: "rootMultiplicity c ?p=max_root_mult ?p"
   using native_complex_polynomial_max_root_exists[OF positive] by blast
 let ?M="rootMultiplicity c ?p" let ?N="rootMultiplicity c ?q"
 have Mpos: "0<?M" using root order_gt_0_iff[OF nonzero, where x=c]
   by (simp only: rootMultiplicity_eq_order[OF nonzero])
 have reverse_threshold: "0<?D+?A-int l*(rho+sigma)" using threshold by arith
 note natural = ramified_exact_pair_top_face_rootMultiplicity_ratio[where a=c, OF l rho sum Q P Qnz Pnz exact Qpos Ppos reverse_threshold]
 have castA: "int(nat ?A)=?A" using Ppos by simp
 have castD: "int(nat ?D)=?D" using Qpos by simp
 have roots: "?D*int ?M=?A*int ?N"
   using arg_cong[where f=int, OF natural] by (simp only: of_nat_mult castA castD)
 have cop': "coprime n d" using cop by (simp only: coprime_commute)
 have divides: "d dvd ?M" using reduced_ratio_root_orders_divide[OF Ppos ratio roots cop'] by blast
 obtain t where multiple: "?M=d*t" using divides by (auto simp: dvd_def)
 have bound: "?M\<le>2*d" using max_root_mult_degree_bound[of ?p] by (simp only: maximum Pdegree)
 have tpos: "0<t" using multiple Mpos by (cases t) auto
 have cast_bound: "int ?M\<le>int(2*d)" using bound by (simp only: of_nat_le_iff)
 have scaled_bound: "int d*int t\<le>int d*2" using cast_bound
   by (simp only: multiple of_nat_mult of_nat_numeral mult.commute)
 have dpositive: "0<int d" using d by simp
 have twobound: "int t\<le>2" by (rule iffD1[OF mult_le_cancel_left_pos[OF dpositive] scaled_bound])
 have cases: "t=1 \<or> t=2" using tpos twobound by arith
 have upper: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>?A"
   using ramified_weight_deg_upper by blast
 have poly: "?p=ramified_face_polynomial l P (int d) ?k"
   by (rule ramified_top_face_polynomial_eq_cut_face[OF l P rho div weight upper])
 have kfactor: "rho*?k=rho*sigma" using ramified_cut_exponent_weight[OF div] by (simp only: rhol)
 have rhonz: "rho\<noteq>0" using rho by arith
 have ksigma: "?k=sigma" by (rule iffD1[OF mult_left_cancel[OF rhonz] kfactor])
 have sigma_value: "sigma=1-int l" using sumone by (simp only: rhol; arith)
 have exponent: "?k=1-int l" by (rule trans[OF ksigma sigma_value])
 have zeroindex: "0\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
   using zero by (simp add: ramified_top_face_polynomial_mem_support_iff)
 have point: "(int d,0)\<in>ramified_pbw_support l P"
   using ramified_pbw_top_laurent_support[OF zeroindex] by (simp only: coord)
 have top: "ramified_weight l rho sigma (int d,0)=rho*int d" by (simp add: ramified_weight_def)
 have upperpoint:
   "\<And>u j. (u,j)\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma (u,j)\<le>rho*int d"
   using upper by (simp only: weight; blast)
 have face_degree: "degree(ramified_face_polynomial l P (int d) ?k)=2*d"
   by (simp only: poly[symmetric] Pdegree)
 have oldend_value: "int d-(?k+int l)*int(degree(ramified_face_polynomial l P (int d) ?k))=-int d"
 proof -
   have "int d-(?k+int l)*int(degree(ramified_face_polynomial l P (int d) ?k))=
     int d-(?k+int l)*int(2*d)"
     by (rule arg_cong[where f="\<lambda>x. int d-(?k+int l)*int x", OF face_degree])
   also have "...=-int d"
     by (simp only: exponent of_nat_mult of_nat_numeral; Groebner_Basis.algebra)
   finally show ?thesis .
 qed
 have oldend: "int d-(?k+int l)*int(degree(ramified_face_polynomial l P (int d) ?k))<0"
   using d by (simp only: oldend_value neg_less_0_iff_less of_nat_0_less_iff)
 have maximumpoly:
   "rootMultiplicity c (ramified_face_polynomial l P (int d) ?k)=max_root_mult(ramified_face_polynomial l P (int d) ?k)"
   by (simp only: poly[symmetric] maximum)
 have negative:
   "int d-(?k+int l)*int(rootMultiplicity c (ramified_face_polynomial l P (int d) ?k))<0"
   by (rule ramifiedCutAut_maxRoot_grade_negative_of_source_companion[OF l rho div sum _ P Q F exact Pnz Fnz point top upperpoint degree face Fweight positive oldend maximumpoly])
     (use Ppos in \<open>simp only: weight\<close>)
 have full: "?M=degree ?p"
 proof (cases "t=1")
   case True
   have face_multiplicity: "rootMultiplicity c (ramified_face_polynomial l P (int d) ?k)=d"
     by (simp only: poly[symmetric] multiple True mult_1_right)
   have step_factor: "?k+int l=1" by (simp only: exponent; Groebner_Basis.algebra)
   have impossible: "(0::int)<0" using negative
     by (simp only: face_multiplicity step_factor mult_1_left diff_self)
   show ?thesis using impossible by simp
 next
   case False
   have "t=2" using cases False by blast
   then show ?thesis by (simp only: multiple Pdegree mult.commute)
 qed
 have cnz: "c\<noteq>0"
 proof
   assume "c=0"
   then have "coeff ?p 0=0" using root by (simp add: poly_0_coeff_0)
   then show False using zero by (simp add: polynomial_support_def)
 qed
 have mate: "?N=degree ?q"
   by (rule ramified_exact_pair_full_degree_root_mate_of_reverse_commutator[OF l rho sum P Q Pnz Qnz exact Ppos Qpos threshold full])
 show ?thesis by (intro exI[of _ c]) (use cnz root full mate in auto)
qed

section \<open>Ramified Corner Companion Full Root\<close>

lemma ramified_normalized_corner_source_companion_full_root_certificate:
 fixes n d h j::nat
 assumes l: "0<l" and rho: "0<rho" and direction: "is_direction rho sigma"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0" and Fnz: "F\<noteq>0"
 and exact: "laurent_comp Q P-laurent_comp P Q=id"
 and Ppos: "0<ramified_weight_deg l rho sigma P" and Qpos: "0<ramified_weight_deg l rho sigma Q"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and d: "0<d" and n: "0<n" and h: "2\<le>h" and cop: "coprime d n"
 and ratio: "ramified_weight_deg l rho sigma Q*int d=ramified_weight_deg l rho sigma P*int n"
 and Pdegree: "degree(ramified_top_face_polynomial l rho sigma P)=d*h"
 and Pcoord: "ramified_pbw_top_laurent l P(d*h)=int d*(int l*int h-1)"
 and Qtop:
   "ramified_weight l rho sigma (int n*(int l*int h-1),n*h)=ramified_weight_deg l rho sigma Q"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 and distinct: "j\<noteq>degree(ramified_top_face_polynomial l rho sigma P)"
 shows "rho dvd int l \<and>
   0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma) \<and>
   (\<exists>c::complex. c\<noteq>0 \<and> poly(ramified_top_face_polynomial l rho sigma P)c=0 \<and>
     rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=degree(ramified_top_face_polynomial l rho sigma P) \<and>
     rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q))"
proof -
 let ?p="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have divides: "rho dvd int l"
   by (rule ramified_normalized_corner_source_companion_rho_dvd_index[OF l rho direction P Q F Pnz Qnz Fnz exact Ppos Qpos degree face Fweight d n h cop ratio Pdegree Pcoord Qtop member distinct])
 have cases: "(degree ?f=1 \<and> rho dvd int l) \<or>
   (degree ?f=2 \<and> ramified_pbw_top_laurent l (-F)2=int l*2-1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l \<and>
    0\<in>polynomial_support ?p \<and> ramified_pbw_top_laurent l P 0=int d)"
   by (rule ramified_normalized_corner_source_companion_endpoint_cases[OF l rho direction P Q F Pnz Qnz Fnz exact Ppos Qpos degree face Fweight d n h cop ratio Pdegree Pcoord Qtop member distinct])
 have Pnonzero: "?p\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have ending:
   "rho*ramified_pbw_top_laurent l P(degree ?p)+int l*sigma*int(degree ?p)=ramified_weight_deg l rho sigma P"
   by (rule native_ramified_top_face_degree_weight[OF Pnonzero])
 have Ptop:
   "ramified_weight l rho sigma (int d*(int l*int h-1),d*h)=ramified_weight_deg l rho sigma P"
   using ending by (simp only: ramified_weight_def fst_conv snd_conv Pdegree Pcoord)
 have threshold:
   "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
   by (rule ramified_exact_pair_normalized_corners_positive_threshold[OF l rho sum P Q Pnz Qnz exact d n h Ppos Qpos Ptop Qtop])
 have witness: "\<exists>c::complex. c\<noteq>0 \<and> poly ?p c=0 \<and>
   rootMultiplicity c ?p=degree ?p \<and> rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=degree(ramified_top_face_polynomial l rho sigma Q)"
 proof (cases "degree ?f=1")
   case True
   have two: "2\<le>degree ?p"
   proof -
     have "1*2\<le>d*h" by (rule mult_le_mono) (use d h in auto)
     then show ?thesis by (simp only: Pdegree mult_1_left)
   qed
   show ?thesis
     using ramified_diagonal_companion_exact_pair_cut_certificate[OF l rho direction P Q F Pnz Qnz Fnz exact Ppos Qpos degree face Fweight True two member distinct]
       by blast
 next
   case False
   have rr: "rho=int l" and ss: "sigma=1-int l" and hh: "h=2"
   and zero: "0\<in>polynomial_support ?p" and coord: "ramified_pbw_top_laurent l P 0=int d"
     using cases False by auto
   have sumone: "rho+sigma=1" by (simp only: rr ss; arith)
   have deg: "degree ?p=2*d" by (simp only: Pdegree hh mult.commute)
   show ?thesis
     by (rule ramified_parallel_corner_companion_full_root[OF l rho rr sumone P Q F Pnz Qnz Fnz exact Ppos Qpos degree face Fweight d cop ratio deg zero coord])
 qed
 show ?thesis by (intro conjI[OF divides] conjI[OF threshold] witness)
qed

end
