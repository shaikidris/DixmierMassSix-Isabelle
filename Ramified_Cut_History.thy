theory Ramified_Cut_History
  imports Ramified_Companion_Budget
begin

text \<open>Ramified canonical end proportions, cut root endpoints, companion strict grades,
full-root corner preservation, finite cut histories, and parallel rigidity.\<close>

section \<open>Ramified Canonical End Proportion\<close>

lemma ramified_exact_pair_canonical_ends_proportional:
  fixes l n d :: nat and rho sigma :: int and P Q :: laurent_operator
  assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
    and comm: "laurent_comp Q P-laurent_comp P Q=id"
    and A: "0<ramified_weight_deg l rho sigma P"
    and D: "0<ramified_weight_deg l rho sigma Q"
    and threshold: "0<ramified_weight_deg l rho sigma P+
      ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    and ratio: "ramified_weight_deg l rho sigma Q*int d=
      ramified_weight_deg l rho sigma P*int n"
  shows "int n*ramified_pbw_top_laurent l P
      (degree (ramified_top_face_polynomial l rho sigma P))=
    int d*ramified_pbw_top_laurent l Q
      (degree (ramified_top_face_polynomial l rho sigma Q)) \<and>
    n*degree (ramified_top_face_polynomial l rho sigma P)=
      d*degree (ramified_top_face_polynomial l rho sigma Q)"
proof -
  let ?a = "ramified_weight_deg l rho sigma P"
  let ?b = "ramified_weight_deg l rho sigma Q"
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma Q"
  let ?u = "degree ?f" let ?v = "degree ?g"
  let ?x = "ramified_pbw_top_laurent l P ?u"
  let ?y = "ramified_pbw_top_laurent l Q ?v"
  have reversed_threshold: "0<?b+?a-int l*(rho+sigma)"
    using threshold by (simp add: add.commute)
  have degree_ratio: "nat ?a*?v=nat ?b*?u"
    by (rule ramified_exact_pair_top_face_degree_ratio[where l=l and rho=rho and sigma=sigma and P=Q and Q=P, OF l rho sum Q P Qnz Pnz comm D A reversed_threshold])
  have degree_ratio_int: "?a*int ?v=?b*int ?u"
    using arg_cong[OF degree_ratio, of int] A D by simp
  have scaled: "?a*(int n*int ?u)=?a*(int d*int ?v)"
  proof -
    have "?a*(int n*int ?u)=(?a*int n)*int ?u" by (simp add: algebra_simps)
    also have "\<dots>=(?b*int d)*int ?u" using ratio by simp
    also have "\<dots>=int d*(?b*int ?u)" by (simp add: algebra_simps)
    also have "\<dots>=int d*(?a*int ?v)" using degree_ratio_int by simp
    also have "\<dots>=?a*(int d*int ?v)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have hy_int: "int n*int ?u=int d*int ?v"
    using scaled A by simp
  have hy: "n*?u=d*?v"
    using hy_int by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
  have fnz: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
  have gnz: "?g\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l Q rho Qnz])
  have fp: "?u\<in>polynomial_support ?f"
    using fnz by (simp add: polynomial_support_def)
  have gp: "?v\<in>polynomial_support ?g"
    using gnz by (simp add: polynomial_support_def)
  have endpointP: "rho*?x+int l*sigma*int ?u=?a"
    using fp by (simp only: ramified_top_face_polynomial_mem_support_iff)
  have endpointQ: "rho*?y+int l*sigma*int ?v=?b"
    using gp by (simp only: ramified_top_face_polynomial_mem_support_iff)
  have endpointP_scaled: "(rho*?x+int l*sigma*int ?u)*int n=?a*int n"
    using endpointP by simp
  have endpointQ_scaled: "(rho*?y+int l*sigma*int ?v)*int d=?b*int d"
    using endpointQ by simp
  have orders_scaled: "int l*sigma*(int n*int ?u)=int l*sigma*(int d*int ?v)"
    using hy_int by simp
  have difference: "rho*(int n*?x-int d*?y)=0"
  proof -
    have "rho*(int n*?x-int d*?y)=
      (rho*?x+int l*sigma*int ?u)*int n-
      (rho*?y+int l*sigma*int ?v)*int d-
      int l*sigma*(int n*int ?u-int d*int ?v)"
      by (simp add: algebra_simps)
    also have "\<dots>=?a*int n-?b*int d"
      by (simp only: endpointP endpointQ hy_int diff_self mult_zero_right diff_0_right)
    also have "\<dots>=0" using ratio by simp
    finally show ?thesis .
  qed
  have difference_zero: "int n*?x-int d*?y=0" using difference rho by simp
  have hx: "int n*?x=int d*?y" using difference_zero by arith
  show ?thesis using hx hy by blast
qed

section \<open>Ramified Cut Root Endpoint\<close>

lemma translated_root_least_coefficient:
  fixes p :: "complex poly"
  assumes pnz: "p\<noteq>0"
  shows "coeff (pcompose p [:c,1:]) (rootMultiplicity c p)\<noteq>0 \<and>
    (\<forall>n. coeff (pcompose p [:c,1:]) n\<noteq>0 \<longrightarrow> rootMultiplicity c p\<le>n)"
proof -
  let ?m = "Polynomial.order c p"
  obtain h where factor: "p=[:-c,1:]^?m*h" and residual: "\<not>[:-c,1:] dvd h"
    using order_decomp[OF pnz, of c] by blast
  have hvalue: "poly h c\<noteq>0" using residual by (auto simp only: poly_eq_0_iff_dvd)
  have linear: "pcompose [:-c,1:] [:c,1:]=[:0,1:]"
    by (simp add: pcompose_pCons algebra_simps)
  have unit_power: "[:0,1:]^?m=monom (1::complex) ?m"
    by (simp add: monom_altdef)
  have composed: "pcompose p [:c,1:]=pcompose ([:-c,1:]^?m*h) [:c,1:]"
    by (rule arg_cong[OF factor])
  have translated: "pcompose p [:c,1:]=monom 1 ?m*pcompose h [:c,1:]"
    using composed by (simp only: pcompose_mult pcompose_power linear unit_power)
  have hzero: "coeff (pcompose h [:c,1:]) 0\<noteq>0"
  proof -
    have "poly (pcompose h [:c,1:]) 0=poly h c" by (simp add: poly_pcompose)
    then show ?thesis using hvalue by (simp add: poly_0_coeff_0)
  qed
  have occupied: "coeff (pcompose p [:c,1:]) ?m\<noteq>0"
    using hzero by (simp add: translated coeff_monom_mult)
  have lower: "\<And>n. coeff (pcompose p [:c,1:]) n\<noteq>0 \<Longrightarrow> ?m\<le>n"
    by (auto simp: translated coeff_monom_mult split: if_splits)
  show ?thesis using occupied lower by (auto simp only: rootMultiplicity_eq_order[OF pnz])
qed

lemma ramifiedCutAut_root_start_on_old_face:
  fixes l j :: nat and rho sigma r i :: int and T :: laurent_operator
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and rho: "0<rho" and divides: "rho dvd int l" and sum: "0<rho+sigma"
    and member: "(i,j)\<in>ramified_pbw_support l T"
    and top: "ramified_weight l rho sigma (i,j)=rho*r"
    and upper: "\<And>u n. (u,n)\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma (u,n)\<le>rho*r"
  shows "((r-ramified_cut_exponent l rho sigma*int(rootMultiplicity c
      (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma))),
      rootMultiplicity c (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)))
      \<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<and>
    ramified_weight l rho sigma
      (r-ramified_cut_exponent l rho sigma*int(rootMultiplicity c
        (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma))),
        rootMultiplicity c (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)))=rho*r) \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<longrightarrow>
      ramified_weight l rho sigma (u,n)=rho*r \<longrightarrow>
      rootMultiplicity c (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma))\<le>n)"
proof -
  let ?k = "ramified_cut_exponent l rho sigma"
  let ?p = "ramified_face_polynomial l T r ?k"
  let ?U = "ramified_cut_aut l rho sigma c T"
  let ?q = "ramified_face_polynomial l ?U r ?k"
  let ?m = "rootMultiplicity c ?p"
  have pnz: "?p\<noteq>0"
    by (rule ramified_face_polynomial_ne_zero_of_weight_point[OF l T rho divides member top])
  have translation: "?q=pcompose ?p [:c,1:]"
    by (rule ramified_cut_aut_face_eq_translate_of_weight_upper[OF l T rho divides sum])
       (rule upper)
  have least: "coeff ?q ?m\<noteq>0 \<and> (\<forall>n. coeff ?q n\<noteq>0 \<longrightarrow> ?m\<le>n)"
    using translated_root_least_coefficient[OF pnz, where c=c] by (auto simp only: translation)
  have U: "?U\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l T])
  have selected: "(r-?k*int ?m,?m)\<in>ramified_pbw_support l ?U"
    using least
      by (auto simp only: ramified_pbw_support_mem_iff[OF l U] ramified_face_polynomial_coeff)
  have selected_weight: "ramified_weight l rho sigma (r-?k*int ?m,?m)=rho*r"
    by (simp add: ramified_weight_def algebra_simps ramified_cut_exponent_weight[OF divides])
  have minimum: "\<forall>u n. (u,n)\<in>ramified_pbw_support l ?U \<longrightarrow>
    ramified_weight l rho sigma (u,n)=rho*r \<longrightarrow> ?m\<le>n"
  proof (intro allI impI)
    fix u n assume point: "(u,n)\<in>ramified_pbw_support l ?U"
      and weight: "ramified_weight l rho sigma (u,n)=rho*r"
    have index: "u=r-?k*int n" by (rule ramified_cut_weight_point_index[OF rho divides weight])
    have occupied: "coeff ?q n\<noteq>0"
      using point
        by (auto simp only: ramified_face_polynomial_coeff index[symmetric]
            ramified_pbw_support_mem_iff[OF l U])
    show "?m\<le>n" using least occupied by blast
  qed
  show ?thesis using selected selected_weight minimum by blast
qed

lemma ramifiedCutAut_root_start_max_grade:
  fixes l j n :: nat and rho sigma r i u :: int and T :: laurent_operator
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
    and rho: "0<rho" and divides: "rho dvd int l" and sum: "0<rho+sigma"
    and member: "(i,j)\<in>ramified_pbw_support l T"
    and top: "ramified_weight l rho sigma (i,j)=rho*r"
    and upper: "\<And>v k. (v,k)\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma (v,k)\<le>rho*r"
    and point: "(u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T)"
    and weight: "ramified_weight l rho sigma (u,n)=rho*r"
  shows "u-int l*int n\<le>
    (r-ramified_cut_exponent l rho sigma*int(rootMultiplicity c
      (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma))))-
    int l*int(rootMultiplicity c (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma)))"
proof -
  let ?m = "rootMultiplicity c (ramified_face_polynomial l T r (ramified_cut_exponent l rho sigma))"
  let ?E = "(r-ramified_cut_exponent l rho sigma*int ?m,?m)"
  have start: "(?E\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<and>
      ramified_weight l rho sigma ?E=rho*r) \<and>
    (\<forall>v k. (v,k)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c T) \<longrightarrow>
      ramified_weight l rho sigma (v,k)=rho*r \<longrightarrow> ?m\<le>k)"
    by (rule ramifiedCutAut_root_start_on_old_face[where c=c, OF l T rho divides sum member top])
       (rule upper)
  have order: "?m\<le>n" using start point weight by blast
  have tie: "ramified_weight l rho sigma ?E=ramified_weight l rho sigma (u,n)"
    using start weight by auto
  have "fst(u,n)-int l*int(snd(u,n))\<le>fst ?E-int l*int(snd ?E)"
    by (rule ramified_face_grade_min_of_order_max[OF l rho sum tie]) (use order in simp)
  then show ?thesis by simp
qed

section \<open>Ramified Cut Companion Strict Grade\<close>

lemma ramifiedCutAut_root_start_grade_ne_zero_of_source_leading_bracket:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and positive: "0<rho*r"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and comm: "laurent_comp Q P-laurent_comp P Q=id"
 and member: "(i,j)\<in>ramified_pbw_support l P"
 and top: "ramified_weight l rho sigma (i,j)=rho*r"
 and upper: "\<And>u n. (u,n)\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma (u,n)\<le>rho*r"
 and F: "F\<in>ramified_operator_algebra l" and Fnz: "F\<noteq>0"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and degree: "ramified_weight_deg l rho sigma
   (laurent_comp (ramified_cut_aut l rho sigma c P) F-laurent_comp F (ramified_cut_aut l rho sigma c P))=
   ramified_weight_deg l rho sigma (ramified_cut_aut l rho sigma c P)"
 and face: "ramified_top_face_polynomial l rho sigma
   (laurent_comp (ramified_cut_aut l rho sigma c P) F-laurent_comp F (ramified_cut_aut l rho sigma c P))=
   ramified_top_face_polynomial l rho sigma (ramified_cut_aut l rho sigma c P)"
 shows "r-ramified_cut_exponent l rho sigma*int(rootMultiplicity c (ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))-
   int l*int(rootMultiplicity c (ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))\<noteq>0"
proof
 let ?k="ramified_cut_exponent l rho sigma"
 let ?m="rootMultiplicity c (ramified_face_polynomial l P r ?k)"
 let ?U="ramified_cut_aut l rho sigma c P"
 assume zero: "r-?k*int ?m-int l*int ?m=0"
 have U: "?U\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l P])
 have endpoints: "((r-?k*int ?m,?m)\<in>ramified_pbw_support l ?U \<and>
   ramified_weight l rho sigma (r-?k*int ?m,?m)=rho*r) \<and>
   (\<forall>u n. (u,n)\<in>ramified_pbw_support l ?U \<longrightarrow>
     ramified_weight l rho sigma (u,n)=rho*r \<longrightarrow> ?m\<le>n)"
   by (rule ramifiedCutAut_root_start_on_old_face[OF l P rho div sum member top upper])
 have upper_set: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>rho*r"
   using upper by auto
 have Uweight: "ramified_weight_deg l rho sigma ?U=rho*r"
   using ramified_cut_aut_top_face_eq_translate[OF l P rho div sum member top upper_set] by blast
 have Unz: "?U\<noteq>0"
   using endpoints l by (auto simp: ramified_pbw_support_def ramified_pbw_coeffs_zero)
 have diagonal: "r-?k*int ?m=int l*int ?m" using zero by arith
 have m: "0<?m"
 proof (rule ccontr)
   assume "\<not>0<?m"
   then have mzero: "?m=0" by arith
   have rzero: "r=0" using diagonal by (simp only: mzero; simp)
   show False using positive by (simp only: rzero; simp)
 qed
 have point: "(int l*int ?m,?m)\<in>ramified_pbw_support l ?U"
   using endpoints by (simp only: diagonal)
 have point_weight:
   "ramified_weight l rho sigma (int l*int ?m,?m)=ramified_weight_deg l rho sigma ?U"
   using endpoints by (simp only: diagonal Uweight; blast)
 have minimum: "?m\<le>n" if "n\<in>polynomial_support(ramified_top_face_polynomial l rho sigma ?U)" for n
 proof -
   have data: "n\<in>Poly_Mapping.keys(ramified_pbw_coeffs l ?U) \<and>
     ramified_weight l rho sigma (ramified_pbw_top_laurent l ?U n,n)=rho*r"
     using that
       by (simp add: ramified_top_face_polynomial_mem_support_iff ramified_weight_def Uweight)
   have atom: "(ramified_pbw_top_laurent l ?U n,n)\<in>ramified_pbw_support l ?U"
     by (rule ramified_pbw_top_laurent_support) (use data in blast)
   show ?thesis using endpoints atom data by blast
 qed
 show False by (rule ramified_no_diagonal_start_of_source_leading_bracket[OF l rho sum U F Unz Fnz
   degree face Fweight m point point_weight minimum])
qed

lemma ramifiedCutAut_maxRoot_grade_negative_of_source_companion:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and positive: "0<rho*r"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and comm: "laurent_comp Q P-laurent_comp P Q=id"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and member: "(i,j)\<in>ramified_pbw_support l P"
 and top: "ramified_weight l rho sigma (i,j)=rho*r"
 and upper: "\<And>u n. (u,n)\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma (u,n)\<le>rho*r"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and old_end:
   "r-(ramified_cut_exponent l rho sigma+int l)*int(degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
 and maximum: "rootMultiplicity c (ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))=
   max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))"
 shows "r-(ramified_cut_exponent l rho sigma+int l)*int(rootMultiplicity c (ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
proof -
 let ?k="ramified_cut_exponent l rho sigma"
 let ?p="ramified_face_polynomial l P r ?k"
 let ?C="ramified_cut_aut l rho sigma c"
 have upper_set: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>rho*r"
 proof (intro ballI)
   fix p assume p: "p\<in>ramified_pbw_support l P"
   obtain u n where coordinates: "p=(u,n)" by (cases p) simp
   show "ramified_weight l rho sigma p\<le>rho*r"
     by (simp only: coordinates; rule upper) (use p in \<open>simp add: coordinates\<close>)
 qed
 have attained: "\<exists>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p=rho*r"
   by (rule bexI[where x="(i,j)"]) (rule top, rule member)
 have Pweight: "ramified_weight_deg l rho sigma P=rho*r"
   by (rule ramified_weight_deg_eq_of_attained_upper[OF attained upper_set])
 have upper_weight:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
   by (simp only: Pweight; rule upper_set)
 have nonpositive: "r-(?k+int l)*int(max_root_mult ?p)\<le>0"
   by (rule ramified_source_companion_cut_grade_nonpositive_of_old_end[OF l rho div sum P F Pnz Fnz
     Pweight upper_weight degree face Fweight Pdegree old_end])
 have transported: "?C F\<noteq>0 \<and> ramified_weight_deg l rho sigma (?C F)=int l*(rho+sigma) \<and>
   ramified_weight_deg l rho sigma (laurent_comp (?C P) (?C F)-laurent_comp (?C F) (?C P))=
     ramified_weight_deg l rho sigma (?C P) \<and>
   ramified_top_face_polynomial l rho sigma (laurent_comp (?C P) (?C F)-laurent_comp (?C F) (?C P))=
     ramified_top_face_polynomial l rho sigma (?C P)"
   by (rule ramified_cut_aut_source_companion[OF l P F rho div sum Pnz Fnz Pweight Fweight degree face])
 have Fpost: "?C F\<in>ramified_operator_algebra l" by (rule ramified_cut_aut_mem[OF l F])
 have Fpostnz: "?C F\<noteq>0" using transported by blast
 have Fpostweight: "ramified_weight_deg l rho sigma (?C F)=int l*(rho+sigma)"
   using transported by blast
 have Fpostdegree: "ramified_weight_deg l rho sigma (laurent_comp (?C P) (?C F)-laurent_comp (?C F) (?C P))=
   ramified_weight_deg l rho sigma (?C P)" using transported by blast
 have Fpostface: "ramified_top_face_polynomial l rho sigma (laurent_comp (?C P) (?C F)-laurent_comp (?C F) (?C P))=
   ramified_top_face_polynomial l rho sigma (?C P)" using transported by blast
 have nonzero: "r-?k*int(rootMultiplicity c ?p)-int l*int(rootMultiplicity c ?p)\<noteq>0"
   by (rule ramifiedCutAut_root_start_grade_ne_zero_of_source_leading_bracket[OF l rho div sum positive
     P Q comm member top upper Fpost Fpostnz Fpostweight Fpostdegree Fpostface])
 have combined_nonzero: "r-(?k+int l)*int(rootMultiplicity c ?p)\<noteq>0"
   using nonzero by (simp add: algebra_simps)
 have combined_nonpositive: "r-(?k+int l)*int(rootMultiplicity c ?p)\<le>0"
   by (simp only: maximum nonpositive)
 show ?thesis using combined_nonzero combined_nonpositive by arith
qed

lemma ramifiedCutAut_exists_maxRoot_negative_grade_of_source_companion:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and positive: "0<rho*r"
 and P: "P\<in>ramified_operator_algebra l"
 and Q: "Q\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and comm: "laurent_comp Q P-laurent_comp P Q=id"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and member: "(i,j)\<in>ramified_pbw_support l P"
 and top: "ramified_weight l rho sigma (i,j)=rho*r"
 and upper: "\<And>u n. (u,n)\<in>ramified_pbw_support l P \<Longrightarrow> ramified_weight l rho sigma (u,n)\<le>rho*r"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and old_end:
   "r-(ramified_cut_exponent l rho sigma+int l)*int(degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
 shows "\<exists>c. poly(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))c=0 \<and>
   rootMultiplicity c (ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))=
     max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)) \<and>
   (r-ramified_cut_exponent l rho sigma*int(max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))),
     max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))\<in>
     ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<and>
   r-(ramified_cut_exponent l rho sigma+int l)*int(max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
proof -
 let ?k="ramified_cut_exponent l rho sigma"
 let ?p="ramified_face_polynomial l P r ?k"
 have upper_set: "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>rho*r"
 proof (intro ballI)
   fix p assume p: "p\<in>ramified_pbw_support l P"
   obtain u n where coordinates: "p=(u,n)" by (cases p) simp
   show "ramified_weight l rho sigma p\<le>rho*r"
     by (simp only: coordinates; rule upper) (use p in \<open>simp add: coordinates\<close>)
 qed
 have attained: "\<exists>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p=rho*r"
   by (rule bexI[where x="(i,j)"]) (rule top, rule member)
 have Pweight: "ramified_weight_deg l rho sigma P=rho*r"
   by (rule ramified_weight_deg_eq_of_attained_upper[OF attained upper_set])
 have upper_weight:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
   by (simp only: Pweight; rule upper_set)
 have equal: "ramified_top_face_polynomial l rho sigma P=?p"
   by (rule ramified_top_face_polynomial_eq_cut_face[OF l P rho div Pweight upper_weight])
 have pdegree: "0<degree ?p" using Pdegree by (simp only: equal)
 obtain c where root: "poly ?p c=0" and maximum: "rootMultiplicity c ?p=max_root_mult ?p"
   using native_complex_polynomial_max_root_exists[OF pdegree] by blast
 have selected: "(r-?k*int(max_root_mult ?p),max_root_mult ?p)\<in>
   ramified_pbw_support l (ramified_cut_aut l rho sigma c P)"
   using ramifiedCutAut_root_start_on_old_face[OF l P rho div sum member top upper, where c=c]
   by (simp only: maximum; blast)
 have negative: "r-(?k+int l)*int(max_root_mult ?p)<0"
   using ramifiedCutAut_maxRoot_grade_negative_of_source_companion[OF l rho div sum positive P Q F comm Pnz Fnz
     member top upper degree face Fweight Pdegree old_end maximum]
   by (simp only: maximum)
 show ?thesis by (intro exI[of _ c]) (use root maximum selected negative in blast)
qed

section \<open>Ramified Full Root Corner Preservation\<close>

lemma ramified_full_degree_root_cut_preserves_canonical_endpoint:
  fixes l :: nat and rho sigma :: int and P :: laurent_operator
  assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l"
    and rho: "0<rho" and divides: "rho dvd int l" and sum: "0<rho+sigma" and Pnz: "P\<noteq>0"
    and full: "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=
      degree (ramified_top_face_polynomial l rho sigma P)"
  shows "(ramified_pbw_top_laurent l P (degree (ramified_top_face_polynomial l rho sigma P)),
      degree (ramified_top_face_polynomial l rho sigma P))
      \<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<and>
    ramified_weight l rho sigma
      (ramified_pbw_top_laurent l P (degree (ramified_top_face_polynomial l rho sigma P)),
        degree (ramified_top_face_polynomial l rho sigma P))=ramified_weight_deg l rho sigma P \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<longrightarrow>
      ramified_weight l rho sigma (u,n)=ramified_weight_deg l rho sigma P \<longrightarrow>
      degree (ramified_top_face_polynomial l rho sigma P)\<le>n)"
proof -
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?N = "degree ?f"
  let ?i = "ramified_pbw_top_laurent l P ?N"
  let ?k = "ramified_cut_exponent l rho sigma"
  let ?r = "?i+?k*int ?N"
  have fnz: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
  have support: "?N\<in>polynomial_support ?f" using fnz by (simp add: polynomial_support_def)
  have key: "?N\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    and endpoint: "rho*?i+int l*sigma*int ?N=ramified_weight_deg l rho sigma P"
    using support by (simp_all only: ramified_top_face_polynomial_mem_support_iff)
  have member: "(?i,?N)\<in>ramified_pbw_support l P"
    by (rule ramified_pbw_top_laurent_support[OF key])
  have endpoint_weight: "ramified_weight l rho sigma (?i,?N)=ramified_weight_deg l rho sigma P"
    using endpoint by (simp add: ramified_weight_def)
  have factor: "ramified_weight l rho sigma (?i,?N)=rho*?r"
    by (rule ramified_cut_weight_factor[OF divides])
  have degree_weight: "ramified_weight_deg l rho sigma P=rho*?r"
    using endpoint_weight factor by simp
  have upper: "\<forall>p\<in>ramified_pbw_support l P.
    ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
    using ramified_weight_deg_upper by blast
  have faces: "?f=ramified_face_polynomial l P ?r ?k"
    by (rule ramified_top_face_polynomial_eq_cut_face[OF l P rho divides degree_weight upper])
  have multiplicity: "rootMultiplicity c (ramified_face_polynomial l P ?r ?k)=?N"
    using full by (simp only: faces[symmetric])
  have bounded: "\<And>u n. (u,n)\<in>ramified_pbw_support l P \<Longrightarrow>
    ramified_weight l rho sigma (u,n)\<le>rho*?r"
  proof -
    fix u n assume member: "(u,n)\<in>ramified_pbw_support l P"
    have "ramified_weight l rho sigma (u,n)\<le>ramified_weight_deg l rho sigma P"
      by (rule ramified_weight_deg_upper[OF member])
    then show "ramified_weight l rho sigma (u,n)\<le>rho*?r" by (simp only: degree_weight)
  qed
  have start: "((?r-?k*int ?N,?N)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<and>
      ramified_weight l rho sigma (?r-?k*int ?N,?N)=rho*?r) \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<longrightarrow>
      ramified_weight l rho sigma (u,n)=rho*?r \<longrightarrow> ?N\<le>n)"
  proof -
    have root_start: "((?r-?k*int(rootMultiplicity c (ramified_face_polynomial l P ?r ?k)),
        rootMultiplicity c (ramified_face_polynomial l P ?r ?k))\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<and>
      ramified_weight l rho sigma (?r-?k*int(rootMultiplicity c (ramified_face_polynomial l P ?r ?k)),
        rootMultiplicity c (ramified_face_polynomial l P ?r ?k))=rho*?r) \<and>
      (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c P) \<longrightarrow>
        ramified_weight l rho sigma (u,n)=rho*?r \<longrightarrow>rootMultiplicity c (ramified_face_polynomial l P ?r ?k)\<le>n)"
      by (rule ramifiedCutAut_root_start_on_old_face[where r="?r" and c=c,
        OF l P rho divides sum member factor]) (rule bounded)
    show ?thesis using root_start by (auto simp: multiplicity)
  qed
  have index: "?r-?k*int ?N=?i" by simp
  show ?thesis using start endpoint_weight by (auto simp: index degree_weight[symmetric])
qed

section \<open>Ramified Corner Companion Endpoints\<close>

lemma native_ramified_top_face_degree_weight:
 assumes nonzero: "ramified_top_face_polynomial l rho sigma P\<noteq>0"
 shows "rho*ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P))+
   int l*sigma*int(degree(ramified_top_face_polynomial l rho sigma P))=ramified_weight_deg l rho sigma P"
proof -
 have occupied: "degree(ramified_top_face_polynomial l rho sigma P)\<in>
   polynomial_support(ramified_top_face_polynomial l rho sigma P)"
   using nonzero by (simp add: polynomial_support_def)
 show ?thesis using occupied by (simp only: ramified_top_face_polynomial_mem_support_iff; blast)
qed

lemma ramified_exists_top_face_min_order_point:
 assumes l: "0<l" and rho: "0<rho" and P: "P\<in>ramified_operator_algebra l" and Pnz: "P\<noteq>0"
 shows "\<exists>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P \<and>
   (\<forall>q\<in>ramified_pbw_support l P. ramified_weight l rho sigma q=ramified_weight_deg l rho sigma P \<longrightarrow> snd p\<le>snd q)"
proof -
 let ?f="ramified_top_face_polynomial l rho sigma P"
 let ?S="polynomial_support ?f"
 let ?N="Min ?S"
 let ?p="(ramified_pbw_top_laurent l P ?N,?N)"
 have nonzero: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have top_coeff: "coeff ?f (degree ?f)\<noteq>0" using nonzero by simp
 have occupied: "degree ?f\<in>?S" using top_coeff
   by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
 have nonempty: "?S\<noteq>{}"
 proof
   assume empty: "?S={}"
   show False using occupied by (simp only: empty empty_iff)
 qed
 have member: "?N\<in>?S" by (rule Min_in[OF polynomial_support_finite nonempty])
 have data: "?N\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<and>
   ramified_weight l rho sigma ?p=ramified_weight_deg l rho sigma P"
   using member by (simp add: ramified_top_face_polynomial_mem_support_iff ramified_weight_def)
 have atom: "?p\<in>ramified_pbw_support l P"
   by (rule ramified_pbw_top_laurent_support) (use data in blast)
 have least: "?N\<le>snd q" if q: "q\<in>ramified_pbw_support l P"
   and qt: "ramified_weight l rho sigma q=ramified_weight_deg l rho sigma P" for q
 proof -
   have upper:
     "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
     using ramified_weight_deg_upper by blast
   have dataq: "snd q\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<and>
     ramified_weight l rho sigma (ramified_pbw_top_laurent l P(snd q),snd q)=ramified_weight_deg l rho sigma P"
     using ramified_face_point_top_laurent_at_order[OF rho q qt upper] by blast
   have memberq: "snd q\<in>?S"
     using dataq by (simp add: ramified_top_face_polynomial_mem_support_iff ramified_weight_def)
   show ?thesis by (rule Min_le[OF polynomial_support_finite memberq])
 qed
 show ?thesis by (intro bexI[of _ ?p]) (use atom data least in auto)
qed

lemma ramified_source_companion_weight_degree_balance:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and Fdegree: "2\<le>degree(ramified_top_face_polynomial l rho sigma (-F))"
 shows "ramified_weight_deg l rho sigma P*int(degree(ramified_top_face_polynomial l rho sigma (-F)))=
   int l*(rho+sigma)*int(degree(ramified_top_face_polynomial l rho sigma P))"
proof -
 let ?g="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?den="of_nat l* of_int rho::complex"
 let ?A="of_int(ramified_weight_deg l rho sigma P)/?den"
 let ?B="of_int(ramified_weight_deg l rho sigma (-F))/?den"
 have scalar: "[:?A:]*(pderiv ?f*?g)-[:?B:]*(?f*pderiv ?g)=?g"
   by (rule native_ramified_source_bracket_scalar[OF l rho sum P F Pnz Fnz degree face Fweight])
 have balance: "?A* of_nat(degree ?f)=?B* of_nat(degree ?g)"
   by (rule derivative_bracket_top_degree_balance[OF Pdegree Fdegree scalar])
 have den: "?den\<noteq>0" using l rho by simp
 have scaled: "(?A* of_nat(degree ?f))*?den=(?B* of_nat(degree ?g))*?den"
   by (rule arg_cong[OF balance])
 have raw: "(of_int(ramified_weight_deg l rho sigma P)::complex)* of_nat(degree ?f)=
   of_int(ramified_weight_deg l rho sigma (-F))* of_nat(degree ?g)"
   using scaled den by (simp add: divide_inverse mult_ac)
 have cast_nat: "(of_int(int n)::complex)= of_nat n" for n by simp
 have grouped: "(of_int(ramified_weight_deg l rho sigma P*int(degree ?f))::complex)=
   of_int(ramified_weight_deg l rho sigma (-F)*int(degree ?g))"
   using raw by (simp only: of_int_mult cast_nat)
 have integers: "ramified_weight_deg l rho sigma P*int(degree ?f)=
   ramified_weight_deg l rho sigma (-F)*int(degree ?g)"
   using grouped by (simp only: of_int_eq_iff)
 show ?thesis using integers by (simp only: ramifiedWeightDeg_neg[OF l F] Fweight)
qed

lemma ramified_source_companion_canonical_endpoint_dichotomy:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 shows "(degree(ramified_top_face_polynomial l rho sigma (-F))=1 \<and>
   ramified_pbw_top_laurent l (-F)(degree(ramified_top_face_polynomial l rho sigma (-F)))=int l) \<or>
   ramified_pbw_top_laurent l P(degree(ramified_top_face_polynomial l rho sigma P))*
     int(degree(ramified_top_face_polynomial l rho sigma (-F)))=
   ramified_pbw_top_laurent l (-F)(degree(ramified_top_face_polynomial l rho sigma (-F)))*
     int(degree(ramified_top_face_polynomial l rho sigma P))"
proof -
 let ?g="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?N="degree ?g" let ?M="degree ?f"
 let ?u="ramified_pbw_top_laurent l P ?N" let ?v="ramified_pbw_top_laurent l (-F) ?M"
 have M: "0<?M"
   by (rule ramified_source_companion_top_face_degree_pos[OF l rho sum P F Pnz Fnz degree face Fweight Pdegree])
 have gnz: "?g\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have fnz: "?f\<noteq>0" using M by auto
 have Nmember: "?N\<in>polynomial_support ?g" using gnz by (simp add: polynomial_support_def)
 have Mmember: "?M\<in>polynomial_support ?f" using fnz by (simp add: polynomial_support_def)
 have Ptop: "rho*?u+int l*sigma*int ?N=ramified_weight_deg l rho sigma P"
   using Nmember by (simp add: ramified_top_face_polynomial_mem_support_iff)
 have Ftop: "rho*?v+int l*sigma*int ?M=int l*(rho+sigma)"
   using Mmember
     by (simp add: ramified_top_face_polynomial_mem_support_iff ramifiedWeightDeg_neg[OF l F]
         Fweight)
 show ?thesis
 proof (cases "?M=1")
   case True
   have vertexfactor: "rho*?v=rho*int l" using Ftop
     by (simp only: True of_nat_1; simp only: algebra_simps; linarith)
   have rhonz: "rho\<noteq>0" using rho by arith
   have vertex: "?v=int l" by (rule iffD1[OF mult_left_cancel[OF rhonz] vertexfactor])
   show ?thesis by (intro disjI1 conjI True vertex)
 next
   case False
   have two: "2\<le>?M" using M False by arith
   have balance: "ramified_weight_deg l rho sigma P*int ?M=int l*(rho+sigma)*int ?N"
     by (rule ramified_source_companion_weight_degree_balance[OF l rho sum P F Pnz Fnz degree face Fweight Pdegree two])
   have left: "(rho*?u+int l*sigma*int ?N)*int ?M=ramified_weight_deg l rho sigma P*int ?M"
     by (rule arg_cong[OF Ptop])
   have right: "(rho*?v+int l*sigma*int ?M)*int ?N=(int l*(rho+sigma))*int ?N"
     by (rule arg_cong[OF Ftop])
   have cancellation: "rho*(?u*int ?M)=rho*(?v*int ?N)"
     using left right balance by (simp only: algebra_simps; linarith)
   have rhonz: "rho\<noteq>0" using rho by arith
   have parallel: "?u*int ?M=?v*int ?N" by (rule iffD1[OF mult_left_cancel[OF rhonz] cancellation])
   show ?thesis by (rule disjI2[OF parallel])
 qed
qed

section \<open>Ramified Finite Cut History\<close>

record ramified_cut_data =
  cut_rho :: int
  cut_sigma :: int
  cut_root :: complex

definition admissible_ramified_cut :: "nat \<Rightarrow> ramified_cut_data \<Rightarrow> bool" where
  "admissible_ramified_cut l a \<longleftrightarrow> 0<cut_rho a \<and> cut_rho a dvd int l \<and>
    cut_sigma a\<le>0 \<and> 0<cut_rho a+cut_sigma a"

definition admissible_ramified_history :: "nat \<Rightarrow> ramified_cut_data list \<Rightarrow> bool" where
  "admissible_ramified_history l cuts \<longleftrightarrow> (\<forall>a\<in>set cuts. admissible_ramified_cut l a)"

fun ramified_finite_cut_aut :: "nat \<Rightarrow> ramified_cut_data list \<Rightarrow> laurent_operator \<Rightarrow> laurent_operator" where
  "ramified_finite_cut_aut l [] T=T"
| "ramified_finite_cut_aut l (a#cuts) T=
    ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) (ramified_finite_cut_aut l cuts T)"

lemma ramified_finite_cut_aut_carrier:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
  shows "ramified_finite_cut_aut l cuts T\<in>ramified_operator_algebra l"
  by (induction cuts) (simp_all add: T ramified_cut_aut_mem[OF l])

lemma ramified_finite_cut_aut_exact_pair:
  assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and bracket: "laurent_comp Q P-laurent_comp P Q=id"
  shows "laurent_comp (ramified_finite_cut_aut l cuts Q) (ramified_finite_cut_aut l cuts P)-
    laurent_comp (ramified_finite_cut_aut l cuts P) (ramified_finite_cut_aut l cuts Q)=id"
proof (induction cuts)
  case Nil
  show ?case using bracket by simp
next
  case (Cons a cuts)
  have Pimage: "ramified_finite_cut_aut l cuts P\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l P])
  have Qimage: "ramified_finite_cut_aut l cuts Q\<in>ramified_operator_algebra l"
    by (rule ramified_finite_cut_aut_carrier[OF l Q])
  have transported: "laurent_comp
      (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) (ramified_finite_cut_aut l cuts Q))
      (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) (ramified_finite_cut_aut l cuts P))-
    laurent_comp
      (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) (ramified_finite_cut_aut l cuts P))
      (ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) (ramified_finite_cut_aut l cuts Q))=id"
    by (rule ramified_cut_aut_exact_pair[OF l Pimage Qimage Cons.IH])
  show ?case using transported by simp
qed

section \<open>Ramified Corner Parallel Rigidity\<close>

lemma ramified_corner_parallel_lattice_multiple:
 fixes l h j::nat and i::int
 assumes h: "0<h" and parallel: "i*int h=int j*(int l*int h-1)"
 shows "\<exists>mu::nat. j=mu*h \<and> i=int mu*(int l*int h-1)"
proof -
 have identity: "int j=int h*(int l*int j-i)" using parallel by (simp only: algebra_simps; linarith)
 have dividesZ: "int h dvd int j" unfolding dvd_def
   by (rule exI[of _ "int l*int j-i"]) (rule identity)
 have divides: "h dvd j" using dividesZ by (simp only: int_dvd_int_iff)
 obtain mu where shape: "j=h*mu" using divides by (auto simp: dvd_def)
 have cast: "int j=int h*int mu" by (simp only: shape of_nat_mult)
 have cross: "i*int h=(int mu*(int l*int h-1))*int h"
   using parallel by (simp only: cast; simp only: algebra_simps; linarith)
 have hnz: "int h\<noteq>0" using h by simp
 have first: "i=int mu*(int l*int h-1)" by (rule iffD1[OF mult_right_cancel[OF hnz] cross])
 show ?thesis by (intro exI[of _ mu]) (use shape first in auto)
qed

lemma ramified_corner_parallel_parameters:
 fixes l h mu j::nat and rho sigma i::int
 assumes l: "0<l" and h: "2\<le>h" and direction: "is_direction rho sigma" and rho: "0<rho"
 and balance: "int mu*(rho*(int l*int h-1)+int l*sigma*int h)=int l*(rho+sigma)"
 and point: "rho*i+int l*sigma*int j=rho*(int l*int h-1)+int l*sigma*int h"
 and grade: "0<i-int l*int j"
 shows "mu=1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l"
proof -
 let ?delta="rho+sigma"
 let ?w="rho*(int l*int h-1)+int l*sigma*int h"
 have delta: "0<?delta" using direction by (simp add: is_direction_def)
 have ld: "0<int l*?delta" using l delta by simp
 have mu: "0<mu"
 proof (rule ccontr)
   assume "\<not>0<mu"
   then have "mu=0" by arith
   then have "int l*?delta=0" using balance by simp
   then show False using ld by arith
 qed
 have grade1: "1\<le>i-int l*int j" using grade by arith
 have expression: "?w=rho*(i-int l*int j)+int l*?delta*int j"
   using point by (simp only: algebra_simps; linarith)
 have first: "rho\<le>rho*(i-int l*int j)"
 proof -
   have "rho*1\<le>rho*(i-int l*int j)" by (rule mult_left_mono[OF grade1]) (use rho in arith)
   then show ?thesis by simp
 qed
 have second: "0\<le>int l*?delta*int j" using ld by simp
 have lower: "rho\<le>?w" using first second by (simp only: expression; arith)
 have mubound: "int mu*rho\<le>int l*?delta"
 proof -
   have "int mu*rho\<le>int mu*?w" by (rule mult_left_mono[OF lower]) simp
   also have "...=int l*?delta" by (rule balance)
   finally show ?thesis .
 qed
 have relation: "int mu*rho=(int l*?delta)*(int mu*int h-1)"
   using balance by (simp only: algebra_simps; linarith)
 have productbound: "(int l*?delta)*(int mu*int h-1)\<le>(int l*?delta)*1"
   using mubound by (simp only: relation mult_1_right)
 have smallZ: "int mu*int h\<le>2"
   using iffD1[OF mult_le_cancel_left_pos[OF ld] productbound] by arith
 have small: "mu*h\<le>2"
 proof -
   have "int(mu*h)\<le>int(2::nat)" using smallZ by (simp only: of_nat_mult of_nat_numeral)
   then show ?thesis by (simp only: of_nat_le_iff)
 qed
 have muone: "mu=1"
 proof (rule ccontr)
   assume "mu\<noteq>1"
   then have two: "2\<le>mu" using mu by arith
   have "(2::nat)*2\<le>mu*h" by (rule mult_le_mono[OF two h])
   then show False using small by arith
 qed
 have htwo: "h=2" using small h by (simp only: muone mult_1_left; arith)
 have rdelta: "rho=int l*?delta" using relation
   by (simp only: muone htwo of_nat_numeral of_nat_1; simp only: algebra_simps; linarith)
 have sdelta: "sigma=?delta*(1-int l)" using rdelta by (simp only: algebra_simps; linarith)
 have rdvd: "?delta dvd rho"
   unfolding dvd_def by (rule exI[of _ "int l"]) (use rdelta in \<open>simp only: mult.commute\<close>)
 have sdvd: "?delta dvd sigma"
   unfolding dvd_def by (rule exI[of _ "1-int l"]) (rule sdelta)
 have castdelta: "int(nat ?delta)=?delta" using delta by simp
 have rnat: "nat ?delta dvd nat(abs rho)" using rdvd by (simp only: dvd_nat_abs_iff castdelta)
 have snat: "nat ?delta dvd nat(abs sigma)" using sdvd by (simp only: dvd_nat_abs_iff castdelta)
 have gcd: "gcd(nat(abs rho))(nat(abs sigma))=1" using direction by (simp add: is_direction_def)
 have one: "nat ?delta dvd (1::nat)" using gcd_greatest[OF rnat snat] by (simp only: gcd)
 have natone: "nat ?delta=1" using one by simp
 have deltaone: "?delta=1" using arg_cong[where f="int", OF natone]
   by (simp only: castdelta of_nat_1)
 have rho_value: "rho=int l" using rdelta by (simp only: deltaone mult_1_right)
 have sigma_value: "sigma=1-int l" using sdelta by (simp only: deltaone mult_1_left)
 show ?thesis by (intro conjI muone htwo rho_value sigma_value)
qed

lemma ramified_corner_parallel_endpoint_rigid:
 fixes l h jF j::nat and rho sigma iF i::int
 assumes l: "0<l" and h: "2\<le>h" and direction: "is_direction rho sigma" and rho: "0<rho"
 and parallel: "iF*int h=int jF*(int l*int h-1)"
 and Fweight: "rho*iF+int l*sigma*int jF=int l*(rho+sigma)"
 and point: "rho*i+int l*sigma*int j=rho*(int l*int h-1)+int l*sigma*int h"
 and grade: "0<i-int l*int j"
 shows "jF=2 \<and> iF=int l*2-1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l"
proof -
 have hpos: "0<h" using h by arith
 obtain mu where jf: "jF=mu*h" and ifirst: "iF=int mu*(int l*int h-1)"
   using ramified_corner_parallel_lattice_multiple[OF hpos parallel] by blast
 have balance: "int mu*(rho*(int l*int h-1)+int l*sigma*int h)=int l*(rho+sigma)"
   using Fweight by (simp only: jf ifirst of_nat_mult; simp only: algebra_simps; linarith)
 have parameters: "mu=1 \<and> h=2 \<and> rho=int l \<and> sigma=1-int l"
   by (rule ramified_corner_parallel_parameters[OF l h direction rho balance point grade])
 show ?thesis using parameters jf ifirst by auto
qed


lemma ramified_primitive_start_point_of_coprime_proportion:
 fixes l d n jP jQ::nat and iP iQ::int
 assumes d: "0<d" and cop: "coprime d n"
 and first: "int n*iP=int d*iQ" and second: "n*jP=d*jQ"
 and grade: "-int d<iP-int l*int jP" and nondiag: "iP-int l*int jP\<noteq>0"
 shows "\<exists>i::int. \<exists>j::nat. iP=int d*i \<and> jP=d*j \<and> 0<i-int l*int j"
proof -
 have copZ: "coprime(int d)(int n)" using cop by (simp only: coprime_int_iff)
 have firstdiv: "int d dvd int n*iP" by (simp only: first) simp
 have seconddiv: "d dvd n*jP" by (simp only: second) simp
 have firstdiv_commuted: "int d dvd iP*int n" using firstdiv by (simp only: mult.commute)
 have di: "int d dvd iP" by (rule iffD1[OF coprime_dvd_mult_left_iff[OF copZ] firstdiv_commuted])
 have seconddiv_commuted: "d dvd jP*n" using seconddiv by (simp only: mult.commute)
 have dj: "d dvd jP" by (rule iffD1[OF coprime_dvd_mult_left_iff[OF cop] seconddiv_commuted])
 obtain i where firstshape: "iP=int d*i" using di by (auto simp: dvd_def)
 obtain j where secondshape: "jP=d*j" using dj by (auto simp: dvd_def)
 have shape: "iP-int l*int jP=int d*(i-int l*int j)"
   by (simp only: firstshape secondshape of_nat_mult; algebra)
 have dZ: "0<int d" using d by simp
 have productbound: "int d*(-1)<int d*(i-int l*int j)"
   using grade by (simp only: shape mult_minus_right mult_1_right)
 have bound: "-1<i-int l*int j" by (rule iffD1[OF mult_less_cancel_left_pos[OF dZ] productbound])
 have nonzero: "i-int l*int j\<noteq>0" using nondiag by (simp only: shape mult_eq_0_iff; blast)
 have positive: "0<i-int l*int j" using bound nonzero by arith
 show ?thesis by (intro exI[of _ i] exI[of _ j]) (use firstshape secondshape positive in auto)
qed

end
