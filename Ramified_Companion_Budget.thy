theory Ramified_Companion_Budget
  imports Ramified_Cut_Top_Face Ramified_First_Face_Poisson Wronskian_Root_Orders
    Weyl_Symbol_Contractions "HOL.Vector_Spaces" Scalar_Companion_Classification
begin

text \<open>Ramified corner endpoint geometry, companion bracket orders, root budgets,
diagonal starts, face power ratios, centralizer lines, and mate root alignment.\<close>

section \<open>Ramified Corner Endpoint Geometry\<close>

lemma ramified_face_weight_grade_identity:
  "r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))-
    (int l*(r+s))*(int(snd E)-int(snd p))=
    ramified_weight l r s p-ramified_weight l r s E"
  by (simp add: ramified_weight_def algebra_simps)

lemma ramified_face_grade_min_of_order_max:
  assumes l: "0<l" and r: "0<r" and sum: "0<r+s"
    and face: "ramified_weight l r s p=ramified_weight l r s E" and order: "snd p\<le>snd E"
  shows "fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
proof -
  have factor: "0<int l*(r+s)" using l sum by (intro mult_pos_pos) auto
  have delta: "0\<le>int(snd E)-int(snd p)" using order by simp
  have nonnegative: "0\<le>(int l*(r+s))*(int(snd E)-int(snd p))"
    by (rule mult_nonneg_nonneg) (use factor delta in auto)
  have identity: "r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))=
    (int l*(r+s))*(int(snd E)-int(snd p))"
    using ramified_face_weight_grade_identity[of r p l E s] face by arith
  have "0\<le>r*((fst p-int l*int(snd p))-(fst E-int l*int(snd E)))"
    using identity nonnegative by simp
  then have "0\<le>(fst p-int l*int(snd p))-(fst E-int l*int(snd E))"
    using r by (auto simp only: zero_le_mult_iff; arith)
  then show ?thesis by arith
qed

lemma ramified_strict_lower_face_order_le_preserved_point:
  assumes l: "0<l" and r: "0<r" and strict: "rho*s<r*sigma"
    and old: "ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
    and tie: "ramified_weight l r s p=ramified_weight l r s E"
  shows "snd p\<le>snd E"
proof -
  have algebra: "r*(ramified_weight l rho sigma p-ramified_weight l rho sigma E)-
    int l*(r*sigma-rho*s)*(int(snd p)-int(snd E))=
    rho*(ramified_weight l r s p-ramified_weight l r s E)"
    by (simp add: ramified_weight_def algebra_simps)
  have identity: "r*(ramified_weight l rho sigma p-ramified_weight l rho sigma E)=
    int l*(r*sigma-rho*s)*(int(snd p)-int(snd E))" using algebra tie by simp
  have factor: "0<int l*(r*sigma-rho*s)" using l strict by (intro mult_pos_pos) auto
  have product: "r*(ramified_weight l rho sigma p-ramified_weight l rho sigma E)\<le>0"
    using r old by (intro mult_nonneg_nonpos) auto
  have inequality: "int l*(r*sigma-rho*s)*(int(snd p)-int(snd E))\<le>0" using identity product by simp
  have cancellation: "int l*(r*sigma-rho*s)*(int(snd p)-int(snd E))\<le>0 \<longleftrightarrow>
    int(snd p)-int(snd E)\<le>0"
    using mult_le_cancel_left_pos[OF factor, of "int(snd p)-int(snd E)" 0] by simp
  have "int(snd p)-int(snd E)\<le>0" using inequality cancellation by blast
  then show ?thesis by simp
qed

lemma ramified_strict_lower_face_preserved_point_min_grade:
  assumes l: "0<l" and r: "0<r" and sum: "0<r+s" and strict: "rho*s<r*sigma"
    and old: "ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
    and tie: "ramified_weight l r s p=ramified_weight l r s E"
  shows "fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
  by (rule ramified_face_grade_min_of_order_max[OF l r sum tie])
    (rule ramified_strict_lower_face_order_le_preserved_point[OF l r strict old tie])

lemma ramified_min_grade_top_canonical_ending:
  fixes T::laurent_operator
  assumes l: "0<l" and carrier: "T\<in>ramified_operator_algebra l"
    and rho: "0<rho" and sum: "0<rho+sigma"
    and E: "E\<in>ramified_pbw_support l T"
    and top: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma T"
    and minimum: "\<And>p. p\<in>ramified_pbw_support l T \<Longrightarrow>
      ramified_weight l rho sigma p=ramified_weight_deg l rho sigma T \<Longrightarrow>
      fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)"
  shows "degree (ramified_top_face_polynomial l rho sigma T)=snd E \<and>
    ramified_pbw_top_laurent l T (snd E)=fst E"
proof -
  have upper:
    "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma T"
    using ramified_weight_deg_upper by blast
  have endpoint: "snd E\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
    ramified_pbw_top_laurent l T (snd E)=fst E \<and>
    ramified_weight l rho sigma (ramified_pbw_top_laurent l T (snd E),snd E)=ramified_weight_deg l rho sigma T"
    by (rule ramified_face_point_top_laurent_at_order[OF rho E top upper])
  have maximal: "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T \<longrightarrow> j\<le>snd E"
  proof (intro ballI impI)
    fix j assume j: "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
      and weight:
        "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=ramified_weight_deg l rho sigma T"
    let ?p = "(ramified_pbw_top_laurent l T j,j)"
    have p: "?p\<in>ramified_pbw_support l T" by (rule ramified_pbw_top_laurent_support[OF j])
    have pw: "ramified_weight l rho sigma ?p=ramified_weight_deg l rho sigma T"
      using weight by (simp add: ramified_weight_def)
    have min: "fst E-int l*int(snd E)\<le>fst ?p-int l*int(snd ?p)" by (rule minimum[OF p pw])
    have identity: "rho*((fst ?p-int l*int(snd ?p))-(fst E-int l*int(snd E)))=
      (int l*(rho+sigma))*(int(snd E)-int(snd ?p))"
      using ramified_face_weight_grade_identity[of rho ?p l E sigma] pw top by arith
    have nonnegative: "0\<le>rho*((fst ?p-int l*int(snd ?p))-(fst E-int l*int(snd E)))"
      using rho min by (intro mult_nonneg_nonneg) auto
    have factor: "0<int l*(rho+sigma)" using l sum by (intro mult_pos_pos) auto
    have "0\<le>(int l*(rho+sigma))*(int(snd E)-int j)" using identity nonnegative by simp
    then have "0\<le>int(snd E)-int j" using factor by (auto simp only: zero_le_mult_iff; arith)
    then show "j\<le>snd E" by simp
  qed
  have degree: "degree (ramified_top_face_polynomial l rho sigma T)=snd E"
    by (rule ramified_top_face_polynomial_nat_degree_of_endpoint)
      (use endpoint maximal in \<open>auto simp: ramified_weight_def\<close>)
  show ?thesis using degree endpoint by blast
qed

lemma ramified_strict_lower_face_canonical_degree_at_preserved_point:
  fixes T::laurent_operator
  assumes l: "0<l" and carrier: "T\<in>ramified_operator_algebra l" and r: "0<r"
    and strict: "rho*s<r*sigma" and E: "E\<in>ramified_pbw_support l T"
    and top: "ramified_weight l r s E=ramified_weight_deg l r s T"
    and old:
      "\<And>p. p\<in>ramified_pbw_support l T \<Longrightarrow> ramified_weight l rho sigma p\<le>ramified_weight l rho sigma E"
  shows "degree (ramified_top_face_polynomial l r s T)=snd E \<and>
    ramified_pbw_top_laurent l T (snd E)=fst E"
proof -
  have upper: "\<forall>p\<in>ramified_pbw_support l T. ramified_weight l r s p\<le>ramified_weight_deg l r s T"
    using ramified_weight_deg_upper by blast
  have endpoint: "snd E\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T) \<and>
    ramified_pbw_top_laurent l T (snd E)=fst E \<and>
    ramified_weight l r s (ramified_pbw_top_laurent l T (snd E),snd E)=ramified_weight_deg l r s T"
    by (rule ramified_face_point_top_laurent_at_order[OF r E top upper])
  have maximal: "\<forall>j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T).
    r*ramified_pbw_top_laurent l T j+int l*s*int j=ramified_weight_deg l r s T \<longrightarrow> j\<le>snd E"
  proof (intro ballI impI)
    fix j assume j: "j\<in>Poly_Mapping.keys (ramified_pbw_coeffs l T)"
      and weight: "r*ramified_pbw_top_laurent l T j+int l*s*int j=ramified_weight_deg l r s T"
    let ?p = "(ramified_pbw_top_laurent l T j,j)"
    have p: "?p\<in>ramified_pbw_support l T" by (rule ramified_pbw_top_laurent_support[OF j])
    have tie: "ramified_weight l r s ?p=ramified_weight l r s E"
      using weight top by (simp add: ramified_weight_def)
    have "snd ?p\<le>snd E"
      by (rule ramified_strict_lower_face_order_le_preserved_point[OF l r strict old[OF p] tie])
    then show "j\<le>snd E" by simp
  qed
  have degree: "degree (ramified_top_face_polynomial l r s T)=snd E"
    by (rule ramified_top_face_polynomial_nat_degree_of_endpoint)
      (use endpoint maximal in \<open>auto simp: ramified_weight_def\<close>)
  show ?thesis using degree endpoint by blast
qed

lemma ramified_normalized_corner_new_face_weight_ratio:
  fixes P Q::laurent_operator
  assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and ptop: "ramified_weight l r s (int d*(int l*int h-1),d*h)=ramified_weight_deg l r s P"
    and qtop: "ramified_weight l r s (int n*(int l*int h-1),n*h)=ramified_weight_deg l r s Q"
  shows "ramified_weight_deg l r s Q*int d=ramified_weight_deg l r s P*int n"
  by (simp only: ptop[symmetric] qtop[symmetric]) (simp add: ramified_weight_def algebra_simps)

lemma ramified_normalized_corner_proportion_mate_coordinates:
  assumes d: "0<d" and x: "int n*iP=int d*iQ" and y: "n*jP=d*jQ"
    and corner_x: "iP=int d*(int l*int h-1)" and corner_y: "jP=d*h"
  shows "iQ=int n*(int l*int h-1) \<and> jQ=n*h"
proof -
  have cancel_x: "int d*iQ=int d*(int n*(int l*int h-1))" using x by (auto simp: corner_x mult_ac)
  have dx: "int d\<noteq>0" using d by simp
  have coordinate_x: "iQ=int n*(int l*int h-1)" using cancel_x dx by simp
  have cancel_y: "d*jQ=d*(n*h)" using y by (auto simp: corner_y mult_ac)
  have coordinate_y: "jQ=n*h" using cancel_y d by simp
  show ?thesis using coordinate_x coordinate_y by blast
qed

lemma ramified_normalized_corner_pair_geometry:
  fixes E F::"int\<times>nat"
  assumes d: "2\<le>d" and n: "2\<le>n" and h: "2\<le>h"
    and E: "E=(int d*(int l*int h-1),d*h)"
    and F: "F=(int n*(int l*int h-1),n*h)"
  shows "fst E-int l*int(snd E)<0 \<and> fst F-int l*int(snd F)<0 \<and>
    2\<le>snd E \<and> 2\<le>snd F \<and> int(snd E)*fst F=int(snd F)*fst E"
proof -
  have eg: "fst E-int l*int(snd E)= -int d" by (simp add: E algebra_simps)
  have fg: "fst F-int l*int(snd F)= -int n" by (simp add: F algebra_simps)
  have dh: "2\<le>d*h"
  proof -
    have "d\<le>d*h" using h mult_left_mono[of 1 h d] by simp
    then show ?thesis using d by arith
  qed
  have nh: "2\<le>n*h"
  proof -
    have "n\<le>n*h" using h mult_left_mono[of 1 h n] by simp
    then show ?thesis using n by arith
  qed
  have parallel: "int(snd E)*fst F=int(snd F)*fst E" by (simp add: E F algebra_simps)
  show ?thesis using eg fg d n dh nh parallel by (simp add: E F)
qed

section \<open>Ramified Adjacent Strict Decrease\<close>

lemma ramified_lower_order_tie_direction_strict_decrease:
  fixes l :: nat and rho sigma r s :: int and E B :: "int\<times>nat"
  assumes l: "0<l" and r: "0<r" and order: "snd B<snd E"
    and old: "ramified_weight l rho sigma B<ramified_weight l rho sigma E"
    and tie: "ramified_weight l r s B=ramified_weight l r s E"
  shows "rho*s<r*sigma"
proof -
  have algebra: "r*(ramified_weight l rho sigma E-ramified_weight l rho sigma B)-
    int l*(int(snd E)-int(snd B))*(r*sigma-rho*s)=
    rho*(ramified_weight l r s E-ramified_weight l r s B)"
    by (simp add: ramified_weight_def algebra_simps)
  have identity: "r*(ramified_weight l rho sigma E-ramified_weight l rho sigma B)=
    int l*(int(snd E)-int(snd B))*(r*sigma-rho*s)"
    using algebra tie by simp
  have delta: "0<int(snd E)-int(snd B)" using order by simp
  have factor: "0<int l*(int(snd E)-int(snd B))"
    by (rule mult_pos_pos) (use l delta in auto)
  have product: "0<r*(ramified_weight l rho sigma E-ramified_weight l rho sigma B)"
    by (rule mult_pos_pos) (use r old in auto)
  have positive: "0<int l*(int(snd E)-int(snd B))*(r*sigma-rho*s)"
    using identity product by simp
  have "0<r*sigma-rho*s"
    using positive factor by (auto simp only: zero_less_mult_iff; arith)
  then show ?thesis by arith
qed

lemma ramified_old_face_min_order_new_tie_strict_decrease:
  fixes l :: nat and rho sigma r s :: int and P :: laurent_operator and E B :: "int\<times>nat"
  assumes l: "0<l" and r: "0<r" and carrier: "P\<in>ramified_operator_algebra l"
    and B: "B\<in>ramified_pbw_support l P"
    and top: "ramified_weight l rho sigma E=ramified_weight_deg l rho sigma P"
    and minimum: "\<And>p. p\<in>ramified_pbw_support l P \<Longrightarrow>
      ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P \<Longrightarrow> snd E\<le>snd p"
    and order: "snd B<snd E"
    and tie: "ramified_weight l r s B=ramified_weight l r s E"
  shows "rho*s<r*sigma"
proof -
  have upper: "ramified_weight l rho sigma B\<le>ramified_weight_deg l rho sigma P"
    by (rule ramified_weight_deg_upper[OF B])
  have unequal: "ramified_weight l rho sigma B\<noteq>ramified_weight_deg l rho sigma P"
  proof
    assume equal: "ramified_weight l rho sigma B=ramified_weight_deg l rho sigma P"
    have "snd E\<le>snd B" by (rule minimum[OF B equal])
    then show False using order by arith
  qed
  have strict: "ramified_weight l rho sigma B<ramified_weight l rho sigma E"
    using upper unequal top by arith
  show ?thesis by (rule ramified_lower_order_tie_direction_strict_decrease[OF l r order strict tie])
qed

section \<open>Ramified Companion Bracket Order\<close>

lemma native_ramified_zero_carrier: "0\<in>ramified_operator_algebra l"
 using laurent_adjoin.scalar[where c="0::complex"]
 by (simp add: ramified_operator_algebra_def laurent_scalar_zero)

lemma native_ramified_neg_carrier:
 "T\<in>ramified_operator_algebra l \<Longrightarrow> -T\<in>ramified_operator_algebra l"
 using ramified_algebra_diff[OF native_ramified_zero_carrier, of T] by simp

lemma native_ramified_pbw_neg:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_coeffs l (-T)=-ramified_pbw_coeffs l T"
 using ramified_pbw_coeffs_diff[OF l native_ramified_zero_carrier T]
 by (simp add: ramified_pbw_coeffs_zero[OF l])

lemma native_ramified_support_neg:
 assumes "0<l" "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_support l (-T)=ramified_pbw_support l T"
 using native_ramified_pbw_neg[OF assms]
 by (auto simp: ramified_pbw_support_def Poly_Mapping.in_keys_iff)

lemma ramifiedWeightDeg_neg:
 assumes "0<l" "T\<in>ramified_operator_algebra l"
 shows "ramified_weight_deg l rho sigma (-T)=ramified_weight_deg l rho sigma T"
 by (simp only: ramified_weight_deg_def native_ramified_support_neg[OF assms])

lemma native_ramified_top_laurent_neg:
 assumes "0<l" "T\<in>ramified_operator_algebra l"
 shows "ramified_pbw_top_laurent l (-T) j=ramified_pbw_top_laurent l T j"
 by (simp add: ramified_pbw_top_laurent_def laurent_top_exponent_def
   native_ramified_pbw_neg[OF assms] Poly_Mapping.in_keys_iff)

lemma native_ramified_top_face_neg:
 assumes "0<l" "T\<in>ramified_operator_algebra l"
 shows "ramified_top_face_polynomial l rho sigma (-T)=-ramified_top_face_polynomial l rho sigma T"
 by (rule poly_eqI)
   (simp add: ramified_top_face_polynomial_coeff ramifiedWeightDeg_neg[OF assms]
     native_ramified_top_laurent_neg[OF assms] native_ramified_pbw_neg[OF assms]
     ramified_pbw_coeff_def Poly_Mapping.in_keys_iff)

lemma ramified_top_face_coeff_of_weight:
 assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
 and rho: "0<rho"
 and weight: "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma T"
 shows "coeff(ramified_top_face_polynomial l rho sigma T) j=ramified_pbw_coeff l T v j"
proof (cases "ramified_pbw_coeff l T v j=0")
 case False
 have point: "(v,j)\<in>ramified_pbw_support l T"
   using False by (simp only: ramified_pbw_support_mem_iff[OF l T] not_False_eq_True)
 have upper: "\<forall>p\<in>ramified_pbw_support l T.
   ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma T"
   using ramified_weight_deg_upper by blast
 have data: "j\<in>Poly_Mapping.keys(ramified_pbw_coeffs l T) \<and>
   ramified_pbw_top_laurent l T j=v"
   using ramified_face_point_top_laurent_at_order[OF rho point weight upper] by simp
 show ?thesis using data weight
   by (simp add: ramified_top_face_polynomial_coeff ramified_weight_def)
next
 case True
 have zero: "coeff(ramified_top_face_polynomial l rho sigma T) j=0"
 proof (rule ccontr)
   assume nonzero: "coeff(ramified_top_face_polynomial l rho sigma T) j\<noteq>0"
   have member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma T)"
     using nonzero by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
   have top: "rho*ramified_pbw_top_laurent l T j+int l*sigma*int j=
     ramified_weight_deg l rho sigma T"
     using member by (simp add: ramified_top_face_polynomial_mem_support_iff)
   have product: "rho*ramified_pbw_top_laurent l T j=rho*v"
     using top weight by (simp only: ramified_weight_def fst_conv snd_conv; arith)
   have rho_ne: "rho\<noteq>0" using rho by arith
   have index: "ramified_pbw_top_laurent l T j=v"
     using product by (simp only: mult_left_cancel[OF rho_ne])
   have "coeff(ramified_top_face_polynomial l rho sigma T) j=0"
     using ramified_top_face_polynomial_coeff_of_mem_support[OF member] True
     by (simp only: index)
   then show False using nonzero by contradiction
 qed
 show ?thesis by (simp only: zero True)
qed

lemma ramified_source_leading_bracket_coeffs:
 assumes l: "0<l" and rho: "0<rho"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and degree: "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_weight_deg l rho sigma P"
 and face: "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_top_face_polynomial l rho sigma P"
 and weight: "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P"
 shows "ramified_pbw_coeff l (laurent_comp P F-laurent_comp F P) v j=
   ramified_pbw_coeff l P v j"
proof -
 let ?H="laurent_comp P F-laurent_comp F P"
 have H: "?H\<in>ramified_operator_algebra l"
   by (intro ramified_algebra_diff ramified_algebra_comp) (rule P F)+
 have Hw: "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma ?H"
   by (simp only: degree weight)
 have "ramified_pbw_coeff l ?H v j=coeff(ramified_top_face_polynomial l rho sigma ?H) j"
   by (rule ramified_top_face_coeff_of_weight[OF l H rho Hw, symmetric])
 also have "...=coeff(ramified_top_face_polynomial l rho sigma P) j"
   by (simp only: face)
 also have "...=ramified_pbw_coeff l P v j"
   by (rule ramified_top_face_coeff_of_weight[OF l P rho weight])
 finally show ?thesis .
qed

lemma ramified_first_face_coeff_of_bracket_coeffs:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Rnz: "R\<noteq>0"
 and bracket: "\<And>j v. ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P \<Longrightarrow>
   ramified_pbw_coeff l (laurent_comp R P-laurent_comp P R) v j=ramified_pbw_coeff l P v j"
 and Rweight: "ramified_weight_deg l rho sigma R=int l*(rho+sigma)"
 and member: "j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P)"
 shows "coeff ([:of_int(ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
   (pderiv(ramified_top_face_polynomial l rho sigma R)*ramified_top_face_polynomial l rho sigma P)-
   [:of_int(ramified_weight_deg l rho sigma R)/(of_nat l*of_int rho):]*
   (ramified_top_face_polynomial l rho sigma R*pderiv(ramified_top_face_polynomial l rho sigma P))) j=
   coeff(ramified_top_face_polynomial l rho sigma P) j"
proof -
 let ?v="ramified_pbw_top_laurent l P j"
 have top: "ramified_weight l rho sigma (?v,j)=ramified_weight_deg l rho sigma P"
   using member by (simp add: ramified_top_face_polynomial_mem_support_iff ramified_weight_def)
 have first: "ramified_weight l rho sigma (?v,j)=ramified_weight_deg l rho sigma R+
   ramified_weight_deg l rho sigma P-int l*(rho+sigma)"
   by (simp only: Rweight top; algebra)
 note coefficient = ramified_commutator_first_face_polynomial_bracket[OF l rho sum R P Rnz Pnz first]
 have raw: "ramified_pbw_coeff l (laurent_comp R P-laurent_comp P R) ?v j=
   coeff ([:of_int(ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
   (pderiv(ramified_top_face_polynomial l rho sigma R)*ramified_top_face_polynomial l rho sigma P)-
   [:of_int(ramified_weight_deg l rho sigma R)/(of_nat l*of_int rho):]*
   (ramified_top_face_polynomial l rho sigma R*pderiv(ramified_top_face_polynomial l rho sigma P))) j"
   using coefficient by (simp only: ramified_pbw_coeff_def)
 have target: "ramified_pbw_coeff l P ?v j=coeff(ramified_top_face_polynomial l rho sigma P) j"
   by (rule ramified_top_face_coeff_of_weight[OF l P rho top, symmetric])
 show ?thesis using raw bracket[OF top] target by simp
qed

lemma ramified_top_face_equation_of_bracket_coeffs:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Rnz: "R\<noteq>0"
 and bracket: "\<And>j v. ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P \<Longrightarrow>
   ramified_pbw_coeff l (laurent_comp R P-laurent_comp P R) v j=ramified_pbw_coeff l P v j"
 and Rweight: "ramified_weight_deg l rho sigma R=int l*(rho+sigma)"
 shows "[:of_int(ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
   (pderiv(ramified_top_face_polynomial l rho sigma R)*ramified_top_face_polynomial l rho sigma P)-
   [:of_int(ramified_weight_deg l rho sigma R)/(of_nat l*of_int rho):]*
   (ramified_top_face_polynomial l rho sigma R*pderiv(ramified_top_face_polynomial l rho sigma P))=
   ramified_top_face_polynomial l rho sigma P"
proof (rule poly_eqI)
 fix j
 let ?f="ramified_top_face_polynomial l rho sigma R"
 let ?g="ramified_top_face_polynomial l rho sigma P"
 let ?D="ramified_weight_deg l rho sigma P"
 let ?A="ramified_weight_deg l rho sigma R"
 let ?H="[:of_int ?D/(of_nat l*of_int rho):]*(pderiv ?f*?g)-
   [:of_int ?A/(of_nat l*of_int rho):]*(?f*pderiv ?g)"
 show "coeff ?H j=coeff ?g j"
 proof (cases "j\<in>polynomial_support ?g")
   case True
   show ?thesis
     by (rule ramified_first_face_coeff_of_bracket_coeffs[OF l rho sum P R Pnz Rnz bracket Rweight True])
 next
   case False
   have gzero: "coeff ?g j=0" using False by (simp add: polynomial_support_def)
   have Hzero: "coeff ?H j=0"
   proof (rule ccontr)
     assume nonzero: "coeff ?H j\<noteq>0"
     have pair_sum: "(\<Sum>n\<in>polynomial_support ?f. \<Sum>m\<in>polynomial_support ?g.
       if n+m=j+1 then (of_int ?D/(of_nat l*of_int rho)*of_nat n-
         of_int ?A/(of_nat l*of_int rho)*of_nat m)*coeff ?f n*coeff ?g m else 0)\<noteq>0"
       using nonzero
         by (simp only: polynomial_derivative_bracket_coeff_support_pairs not_False_eq_True)
     obtain n where n: "n\<in>polynomial_support ?f"
       and nsum: "(\<Sum>m\<in>polynomial_support ?g.
       if n+m=j+1 then (of_int ?D/(of_nat l*of_int rho)*of_nat n-
         of_int ?A/(of_nat l*of_int rho)*of_nat m)*coeff ?f n*coeff ?g m else 0)\<noteq>0"
       using pair_sum by (rule sum.not_neutral_contains_not_neutral)
     obtain m where m: "m\<in>polynomial_support ?g"
       and bracket_term: "(if n+m=j+1 then (of_int ?D/(of_nat l*of_int rho)*of_nat n-
         of_int ?A/(of_nat l*of_int rho)*of_nat m)*coeff ?f n*coeff ?g m else 0)\<noteq>0"
       using nsum by (rule sum.not_neutral_contains_not_neutral)
     have indices: "n+m=j+1" using bracket_term by (auto split: if_splits)
     have cast_indices: "int n+int m=int j+1"
       using arg_cong[where f=int, OF indices] by (simp only: of_nat_add of_nat_1)
     have cast_j: "int j=int n+int m-1" using cast_indices by arith
     have ntop: "rho*ramified_pbw_top_laurent l R n+int l*sigma*int n=?A"
       using n by (simp add: ramified_top_face_polynomial_mem_support_iff)
     have mtop: "rho*ramified_pbw_top_laurent l P m+int l*sigma*int m=?D"
       using m by (simp add: ramified_top_face_polynomial_mem_support_iff)
     let ?v="ramified_pbw_top_laurent l R n+ramified_pbw_top_laurent l P m-int l"
     have expanded_weight: "ramified_weight l rho sigma (?v,j)=
       (rho*ramified_pbw_top_laurent l R n+int l*sigma*int n)+
       (rho*ramified_pbw_top_laurent l P m+int l*sigma*int m)-int l*(rho+sigma)"
       by (simp only: ramified_weight_def fst_conv snd_conv cast_j; algebra)
     have top: "ramified_weight l rho sigma (?v,j)=?D"
       using expanded_weight ntop mtop Rweight by simp
     have first: "ramified_weight l rho sigma (?v,j)=?A+?D-int l*(rho+sigma)"
       using top by (simp only: Rweight; algebra)
     have raw: "ramified_pbw_coeff l (laurent_comp R P-laurent_comp P R) ?v j=coeff ?H j"
       using ramified_commutator_first_face_polynomial_bracket[OF l rho sum R P Rnz Pnz first]
       by (simp only: ramified_pbw_coeff_def)
     have zero: "ramified_pbw_coeff l P ?v j=0"
       using ramified_top_face_coeff_of_weight[OF l P rho top] gzero by simp
     have "coeff ?H j=0" using raw bracket[OF top] zero by simp
     then show False using nonzero by contradiction
   qed
   show ?thesis by (simp only: Hzero gzero)
 qed
qed

lemma native_ramified_source_bracket_scalar:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree: "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_weight_deg l rho sigma P"
 and face: "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 shows "[:of_int(ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
   (pderiv(ramified_top_face_polynomial l rho sigma (-F))*ramified_top_face_polynomial l rho sigma P)-
   [:of_int(ramified_weight_deg l rho sigma (-F))/(of_nat l*of_int rho):]*
   (ramified_top_face_polynomial l rho sigma (-F)*pderiv(ramified_top_face_polynomial l rho sigma P))=
   ramified_top_face_polynomial l rho sigma P"
proof -
 have additive: "P(x+y)=P x+P y" for x y
   using ramified_operator_algebra_linear[OF P] unfolding laurent_linear_def by blast
 have Pzero: "P 0=0" using additive[of 0 0] by simp
 have neg: "P(-x)=-P x" for x
 proof -
   have eq: "P(-x)+P x=0" using additive[of "-x" x] Pzero by simp
   show ?thesis using eq by (simp only: eq_neg_iff_add_eq_0)
 qed
 have swapped: "laurent_comp (-F) P-laurent_comp P (-F)=laurent_comp P F-laurent_comp F P"
   by (rule ext) (simp add: laurent_comp_def neg)
 have negative_F: "-F\<in>ramified_operator_algebra l" by (rule native_ramified_neg_carrier[OF F])
 have negative_Fnz: "-F\<noteq>0" using Fnz by simp
 have bracket: "ramified_pbw_coeff l (laurent_comp (-F) P-laurent_comp P (-F)) v j=
   ramified_pbw_coeff l P v j"
   if "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P" for j v
   by (simp only: swapped;
       rule ramified_source_leading_bracket_coeffs[OF l rho P F degree face that])
 have negative_weight: "ramified_weight_deg l rho sigma (-F)=int l*(rho+sigma)"
   by (simp only: ramifiedWeightDeg_neg[OF l F] Fweight)
 show ?thesis by (rule ramified_top_face_equation_of_bracket_coeffs[OF l rho sum P negative_F
   Pnz negative_Fnz bracket negative_weight])
qed

section \<open>Ramified Companion Root Budget\<close>

lemma ramified_source_companion_top_face_root_count:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree: "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_weight_deg l rho sigma P"
 and face: "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 shows "card(set_mset(proots(ramified_top_face_polynomial l rho sigma P)))\<le>
   degree(ramified_top_face_polynomial l rho sigma (-F))"
proof -
 let ?g="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?A="of_int(ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho)::complex"
 let ?B="of_int(ramified_weight_deg l rho sigma (-F))/(of_nat l*of_int rho)::complex"
 have scalar: "[:?A:]*(pderiv ?f*?g)-[:?B:]*(?f*pderiv ?g)=?g"
   by (rule native_ramified_source_bracket_scalar[OF l rho sum P F Pnz Fnz degree face Fweight])
 have g: "?g\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
 have sum_nz: "rho+sigma\<noteq>0" using sum by arith
 have weight_nz: "ramified_weight_deg l rho sigma (-F)\<noteq>0"
   using l sum_nz by (simp only: ramifiedWeightDeg_neg[OF l F] Fweight) simp
 have B: "?B\<noteq>0" using weight_nz l rho by simp
 have "card {z. poly ?g z=0}\<le>degree ?f"
   by (rule derivative_bracket_root_count[OF g B scalar])
 then show ?thesis by (simp only: set_count_proots[OF g])
qed

lemma ramified_source_companion_cut_maxRoot_budget:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and weight: "ramified_weight_deg l rho sigma P=rho*r"
 and upper:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
 and degree: "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_weight_deg l rho sigma P"
 and face: "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=
   ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 shows "degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))\<le>
   degree(ramified_top_face_polynomial l rho sigma (-F))*
   max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))"
proof -
 have equal: "ramified_top_face_polynomial l rho sigma P=
   ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)"
   by (rule ramified_top_face_polynomial_eq_cut_face[OF l P rho div weight upper])
 have bound: "card(set_mset(proots(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))))\<le>
   degree(ramified_top_face_polynomial l rho sigma (-F))"
   using ramified_source_companion_top_face_root_count[OF l rho sum P F Pnz Fnz degree face Fweight]
   by (simp only: equal)
 show ?thesis by (rule complex_polynomial_companion_root_budget[OF bound])
qed

lemma ramified_cut_endpoint_grade_nonpositive_of_companion:
 fixes rho sigma r::int and l N M m::nat
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and M: "0<M"
 and companion: "r*int M=(int l+ramified_cut_exponent l rho sigma)*int N"
 and roots: "N\<le>M*m"
 shows "r-(ramified_cut_exponent l rho sigma+int l)*int m\<le>0"
proof -
 have positive: "0<int l+ramified_cut_exponent l rho sigma"
   using ramified_cut_exponent_gt_neg_index[OF l rho div sum] by arith
 have cast_roots: "int N\<le>int M*int m" using roots
   by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
 have product: "(int l+ramified_cut_exponent l rho sigma)*int N\<le>
   (int l+ramified_cut_exponent l rho sigma)*(int M*int m)"
   by (rule mult_left_mono[OF cast_roots]) (use positive in arith)
 have factor: "(r-(ramified_cut_exponent l rho sigma+int l)*int m)*int M\<le>0"
   using product by (simp only: companion[symmetric]; simp add: algebra_simps)
 have Mpos: "0<int M" using M by simp
 show ?thesis using factor Mpos by (simp only: mult_le_0_iff) auto
qed

lemma ramified_source_companion_endpoint_degree_identity:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and weight: "ramified_weight_deg l rho sigma P=rho*r"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and Fdegree: "2\<le>degree(ramified_top_face_polynomial l rho sigma (-F))"
 shows "r*int(degree(ramified_top_face_polynomial l rho sigma (-F)))=
   (int l+ramified_cut_exponent l rho sigma)*int(degree(ramified_top_face_polynomial l rho sigma P))"
proof -
 let ?g="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?den="of_nat l*of_int rho::complex"
 let ?A="of_int(ramified_weight_deg l rho sigma P)/?den"
 let ?B="of_int(ramified_weight_deg l rho sigma (-F))/?den"
 have scalar: "[:?A:]*(pderiv ?f*?g)-[:?B:]*(?f*pderiv ?g)=?g"
   by (rule native_ramified_source_bracket_scalar[OF l rho sum P F Pnz Fnz degree face Fweight])
 have balance: "?A*of_nat(degree ?f)=?B*of_nat(degree ?g)"
   by (rule derivative_bracket_top_degree_balance[OF Pdegree Fdegree scalar])
 have den: "?den\<noteq>0" using l rho by simp
 have scaled: "(?A*of_nat(degree ?f))*?den=(?B*of_nat(degree ?g))*?den"
   by (rule arg_cong[OF balance])
 have raw: "(of_int(ramified_weight_deg l rho sigma P)::complex)*of_nat(degree ?f)=
   of_int(ramified_weight_deg l rho sigma (-F))*of_nat(degree ?g)"
   using scaled den by (simp add: divide_inverse mult_ac)
 have cast_nat: "(of_int(int n)::complex)=of_nat n" for n by simp
 have grouped: "(of_int(ramified_weight_deg l rho sigma P*int(degree ?f))::complex)=
   of_int(ramified_weight_deg l rho sigma (-F)*int(degree ?g))"
   using raw by (simp only: of_int_mult cast_nat)
 have integers: "ramified_weight_deg l rho sigma P*int(degree ?f)=
   ramified_weight_deg l rho sigma (-F)*int(degree ?g)"
   using grouped by (simp only: of_int_eq_iff)
 have cut: "rho*ramified_cut_exponent l rho sigma=int l*sigma"
   using ramified_cut_weight_factor[OF div, where i=0 and j=1 and sigma=sigma]
   by (simp add: ramified_weight_def)
 have factor_weight: "rho*(int l+ramified_cut_exponent l rho sigma)=int l*(rho+sigma)"
 proof -
   have "rho*(int l+ramified_cut_exponent l rho sigma)=rho*int l+rho*ramified_cut_exponent l rho sigma"
     by algebra
   also have "...=rho*int l+int l*sigma" by (simp only: cut)
   also have "...=int l*(rho+sigma)" by algebra
   finally show ?thesis .
 qed
 have raw_integer: "(rho*r)*int(degree ?f)=(int l*(rho+sigma))*int(degree ?g)"
   using integers by (simp only: weight ramifiedWeightDeg_neg[OF l F] Fweight)
 have expanded:
   "rho*(r*int(degree ?f))=rho*((int l+ramified_cut_exponent l rho sigma)*int(degree ?g))"
 proof -
   have "rho*(r*int(degree ?f))=(rho*r)*int(degree ?f)" by algebra
   also have "...=(int l*(rho+sigma))*int(degree ?g)" by (rule raw_integer)
   also have "...=(rho*(int l+ramified_cut_exponent l rho sigma))*int(degree ?g)"
     by (simp only: factor_weight)
   also have "...=rho*((int l+ramified_cut_exponent l rho sigma)*int(degree ?g))" by algebra
   finally show ?thesis .
 qed
 have rho_ne: "rho\<noteq>0" using rho by arith
 show ?thesis using expanded by (simp only: mult_left_cancel[OF rho_ne])
qed

lemma ramified_source_companion_top_face_degree_pos:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 shows "0<degree(ramified_top_face_polynomial l rho sigma (-F))"
proof -
 let ?g="ramified_top_face_polynomial l rho sigma P"
 have roots_nonempty: "proots ?g\<noteq>{#}"
   using size_proots_complex[of ?g] Pdegree by auto
 have roots_positive: "0<card(set_mset(proots ?g))"
   using roots_nonempty by (auto simp: card_gt_0_iff)
 have bound: "card(set_mset(proots ?g))\<le>degree(ramified_top_face_polynomial l rho sigma (-F))"
   by (rule ramified_source_companion_top_face_root_count[OF l rho sum P F Pnz Fnz degree face Fweight])
 show ?thesis using roots_positive bound by arith
qed

lemma ramified_source_companion_cut_grade_nonpositive:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and weight: "ramified_weight_deg l rho sigma P=rho*r"
 and upper:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and Fdegree: "2\<le>degree(ramified_top_face_polynomial l rho sigma (-F))"
 shows "r-(ramified_cut_exponent l rho sigma+int l)*
   int(max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))\<le>0"
proof -
 have equal:
   "ramified_top_face_polynomial l rho sigma P=ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)"
   by (rule ramified_top_face_polynomial_eq_cut_face[OF l P rho div weight upper])
 have budget: "degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))\<le>
   degree(ramified_top_face_polynomial l rho sigma (-F))*max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma))"
   by (rule ramified_source_companion_cut_maxRoot_budget[OF l rho div sum P F Pnz Fnz weight upper degree face Fweight])
 have identity: "r*int(degree(ramified_top_face_polynomial l rho sigma (-F)))=
   (int l+ramified_cut_exponent l rho sigma)*int(degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))"
   using ramified_source_companion_endpoint_degree_identity[OF l rho div sum P F Pnz Fnz weight degree face Fweight Pdegree Fdegree]
   by (simp only: equal)
 have positive: "0<degree(ramified_top_face_polynomial l rho sigma (-F))" using Fdegree by arith
 show ?thesis
   by (rule ramified_cut_endpoint_grade_nonpositive_of_companion[OF l rho div sum positive identity budget])
qed

lemma ramified_source_companion_linear_cut_grade_negative:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and weight: "ramified_weight_deg l rho sigma P=rho*r"
 and upper:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and linear: "degree(ramified_top_face_polynomial l rho sigma (-F))=1"
 and old_end:
   "r-(ramified_cut_exponent l rho sigma+int l)*int(degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
 shows "r-(ramified_cut_exponent l rho sigma+int l)*int(max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
proof -
 let ?p="ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)"
 have budget: "degree ?p\<le>max_root_mult ?p"
   using ramified_source_companion_cut_maxRoot_budget[OF l rho div sum P F Pnz Fnz weight upper degree face Fweight]
   by (simp only: linear mult_1_left)
 have cast_budget: "int(degree ?p)\<le>int(max_root_mult ?p)" using budget by simp
 have positive: "0<ramified_cut_exponent l rho sigma+int l"
   using ramified_cut_exponent_gt_neg_index[OF l rho div sum] by arith
 have product: "(ramified_cut_exponent l rho sigma+int l)*int(degree ?p)\<le>
   (ramified_cut_exponent l rho sigma+int l)*int(max_root_mult ?p)"
   by (rule mult_left_mono[OF cast_budget]) (use positive in arith)
 show ?thesis using old_end product by arith
qed

lemma ramified_source_companion_cut_grade_nonpositive_of_old_end:
 assumes l: "0<l" and rho: "0<rho" and div: "rho dvd int l" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and weight: "ramified_weight_deg l rho sigma P=rho*r"
 and upper:
   "\<forall>p\<in>ramified_pbw_support l P. ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and Pdegree: "0<degree(ramified_top_face_polynomial l rho sigma P)"
 and old_end:
   "r-(ramified_cut_exponent l rho sigma+int l)*int(degree(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
 shows "r-(ramified_cut_exponent l rho sigma+int l)*int(max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))\<le>0"
proof (cases "degree(ramified_top_face_polynomial l rho sigma (-F))=1")
 case True
 have strict:
   "r-(ramified_cut_exponent l rho sigma+int l)*int(max_root_mult(ramified_face_polynomial l P r (ramified_cut_exponent l rho sigma)))<0"
   by (rule ramified_source_companion_linear_cut_grade_negative[OF l rho div sum P F Pnz Fnz weight upper degree face Fweight True old_end])
 show ?thesis using strict by arith
next
 case False
 have positive: "0<degree(ramified_top_face_polynomial l rho sigma (-F))"
   by (rule ramified_source_companion_top_face_degree_pos[OF l rho sum P F Pnz Fnz degree face Fweight Pdegree])
 have two: "2\<le>degree(ramified_top_face_polynomial l rho sigma (-F))" using positive False by arith
 show ?thesis
   by (rule ramified_source_companion_cut_grade_nonpositive[OF l rho div sum P F Pnz Fnz weight upper degree face Fweight Pdegree two])
qed

section \<open>Ramified Face Power Ratio\<close>

lemma polynomial_power_ratio_of_weighted_derivative_zero:
  fixes f g :: "complex poly"
  assumes "0<A" "0<D" "f\<noteq>0" "g\<noteq>0"
    "[:of_nat D:]*(pderiv f*g)-[:of_nat A:]*(f*pderiv g)=0"
  shows "\<exists>c. c\<noteq>0 \<and> f^D=[:c:]*g^A"
proof -
  obtain a where A: "A=Suc a" using assms(1) by (cases A) auto
  obtain d where D: "D=Suc d" using assms(2) by (cases D) auto
  have br: "[:of_nat (Suc d):]*(pderiv f*g)-[:of_nat (Suc a):]*(f*pderiv g)=0"
    using assms(5) by (simp only: A D)
  have df: "pderiv (f^D) = smult (of_nat (Suc d)) (f^d) * pderiv f"
    by (simp only: D pderiv_power_Suc)
  have dg: "pderiv (g^A) = smult (of_nat (Suc a)) (g^a) * pderiv g"
    by (simp only: A pderiv_power_Suc)
  have smult_const: "smult c h = [:c:]*h" for c and h :: "complex poly" by simp
  have identity: "polynomial_wronskian (f^D) (g^A)=
    -(f^d*g^a)*([:of_nat (Suc d):]*(pderiv f*g)-[:of_nat (Suc a):]*(f*pderiv g))"
    by (simp only: polynomial_wronskian_def df dg; simp only: A D smult_const power_Suc;
      simp only: algebra_simps mult_minus_left mult_minus_right; simp only: add_uminus_conv_diff diff_self)
  have W: "polynomial_wronskian (f^D) (g^A)=0" using identity br by simp
  obtain c where ratio: "f^D=[:c:]*g^A"
    using polynomial_wronskian_zero_scalar_ratio[OF power_not_zero[OF assms(4)] W] by blast
  have "c\<noteq>0" using ratio assms(3) by auto
  then show ?thesis using ratio by blast
qed

lemma polynomial_weighted_derivative_clear_denominator:
  fixes f g :: "complex poly" and A D den :: complex
  assumes "den\<noteq>0" "[:D/den:]*(pderiv f*g)-[:A/den:]*(f*pderiv g)=0"
  shows "[:D:]*(pderiv f*g)-[:A:]*(f*pderiv g)=0"
proof -
  have mult: "[:den:]*([:D/den:]*(pderiv f*g)-[:A/den:]*(f*pderiv g))=0"
    using assms(2) by simp
  have cd: "[:den:]*[:D/den:]=[:D:]" using assms(1) by simp
  have ca: "[:den:]*[:A/den:]=[:A:]" using assms(1) by simp
  show ?thesis using mult by (simp only: right_diff_distrib mult.assoc[symmetric] cd ca)
qed

lemma ramified_exact_pair_top_face_power_ratio:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0" "laurent_comp P Q-laurent_comp Q P=id"
    "0<ramified_weight_deg l rho sigma P" "0<ramified_weight_deg l rho sigma Q"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  shows "\<exists>c. c\<noteq>0 \<and>
    ramified_top_face_polynomial l rho sigma P ^ nat (ramified_weight_deg l rho sigma Q)=
    [:c:] * ramified_top_face_polynomial l rho sigma Q ^ nat (ramified_weight_deg l rho sigma P)"
proof -
  let ?f="ramified_top_face_polynomial l rho sigma P"
  let ?g="ramified_top_face_polynomial l rho sigma Q"
  let ?A="ramified_weight_deg l rho sigma P"
  let ?D="ramified_weight_deg l rho sigma Q"
  let ?den="of_nat l*of_int rho::complex"
  have fnz: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF assms(1,4,2,6)])
  have gnz: "?g\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF assms(1,5,2,7)])
  have den: "?den\<noteq>0" using assms(1,2) by simp
  have br: "[:of_int ?D/?den:]*(pderiv ?f*?g)-[:of_int ?A/?den:]*(?f*pderiv ?g)=0"
    by (rule ramified_exact_pair_top_face_bracket_eq_zero[OF assms(1,2,3,4,5,6,7,8,11)])
  have clear: "[:of_int ?D:]*(pderiv ?f*?g)-[:of_int ?A:]*(?f*pderiv ?g)=0"
    by (rule polynomial_weighted_derivative_clear_denominator[OF den br])
  have Acast: "of_nat (nat ?A)=(of_int ?A::complex)" using assms(9) by simp
  have Dcast: "of_nat (nat ?D)=(of_int ?D::complex)" using assms(10) by simp
  have natbr: "[:of_nat (nat ?D):]*(pderiv ?f*?g)-[:of_nat (nat ?A):]*(?f*pderiv ?g)=0"
    using clear by (simp only: Acast Dcast)
  show ?thesis by (rule polynomial_power_ratio_of_weighted_derivative_zero[OF _ _ fnz gnz natbr])
    (use assms(9,10) in auto)
qed

section \<open>Ramified Companion Diagonal Start\<close>

lemma ramified_no_diagonal_start_of_source_leading_bracket:
 assumes l: "0<l" and rho: "0<rho" and sum: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and F: "F\<in>ramified_operator_algebra l"
 and Pnz: "P\<noteq>0" and Fnz: "F\<noteq>0"
 and degree:
   "ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P"
 and face:
   "ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
 and Fweight: "ramified_weight_deg l rho sigma F=int l*(rho+sigma)"
 and m: "0<m" and point: "(int l*int m,m)\<in>ramified_pbw_support l P"
 and top: "ramified_weight l rho sigma (int l*int m,m)=ramified_weight_deg l rho sigma P"
 and minimum: "\<And>j. j\<in>polynomial_support(ramified_top_face_polynomial l rho sigma P) \<Longrightarrow> m\<le>j"
 shows False
proof -
 let ?g="ramified_top_face_polynomial l rho sigma P"
 let ?f="ramified_top_face_polynomial l rho sigma (-F)"
 let ?D="ramified_weight_deg l rho sigma P"
 let ?A="ramified_weight_deg l rho sigma (-F)"
 let ?den="of_nat l*of_int rho::complex"
 have first: "coeff ?g m\<noteq>0"
   using point ramified_top_face_coeff_of_weight[OF l P rho top]
   by (simp only: ramified_pbw_support_mem_iff[OF l P] not_False_eq_True)
 have low: "coeff ?g j=0" if "j<m" for j
 proof (rule ccontr)
   assume nonzero: "coeff ?g j\<noteq>0"
   have membership: "j\<in>polynomial_support ?g" using nonzero
     by (simp only: polynomial_support_def mem_Collect_eq not_False_eq_True)
   have bound: "m\<le>j" by (rule minimum[OF membership])
   show False using bound that by arith
 qed
 have expression: "?D=rho*(int l*int m)+int l*sigma*int m"
   using top by (simp add: ramified_weight_def)
 have integer: "?D=?A*int m"
   by (simp only: expression ramifiedWeightDeg_neg[OF l F] Fweight; algebra)
 have cast_nat: "(of_int(int m)::complex)=of_nat m" by simp
 have cast: "(of_int ?D::complex)=of_int ?A*of_nat m"
   by (simp only: integer of_int_mult cast_nat)
 have diagonal: "of_int ?D/?den=(of_int ?A/?den)*of_nat m"
   by (simp only: cast divide_inverse; algebra)
 have integer_sum_nonzero: "rho+sigma\<noteq>0" using sum by arith
 have complex_sum_nonzero: "(of_int rho+of_int sigma::complex)\<noteq>0"
   using integer_sum_nonzero by (simp only: of_int_add[symmetric] of_int_eq_0_iff not_False_eq_True)
 have beta: "(of_int ?A/?den::complex)\<noteq>0"
   using l rho complex_sum_nonzero by (simp add: ramifiedWeightDeg_neg[OF l F] Fweight)
 have scalar: "[:of_int ?D/?den:]*(pderiv ?f*?g)-[:of_int ?A/?den:]*(?f*pderiv ?g)=?g"
   by (rule native_ramified_source_bracket_scalar[OF l rho sum P F Pnz Fnz degree face Fweight])
 have impossible: "[:of_int ?D/?den:]*pderiv ?f*?g-[:of_int ?A/?den:]*?f*pderiv ?g\<noteq>?g"
   by (rule diagonal_lowest_order_bracket_ne[OF m beta first low diagonal])
 have transported: "[:of_int ?D/?den:]*pderiv ?f*?g-[:of_int ?A/?den:]*?f*pderiv ?g=?g"
   using scalar by (simp only: mult.assoc)
 show False by (rule notE[OF impossible transported])
qed

section \<open>Ramified Face Centralizer Line\<close>

text \<open>Dimension bound for the ramified face centralizer line: polynomial solution
sets are measured by the vector-space dimension of their span.\<close>

interpretation complex_poly: vector_space "smult :: complex \<Rightarrow> complex poly \<Rightarrow> complex poly"
 by standard (simp_all add: smult_add_right smult_add_left smult_smult)

lemma weighted_derivative_kernel_scalar_ratio:
 fixes f g h :: "complex poly" and a b :: complex
 assumes "a\<noteq>0" "f\<noteq>0" "h\<noteq>0"
   "[:a:]*f*pderiv g-[:b:]*pderiv f*g=0"
   "[:a:]*f*pderiv h-[:b:]*pderiv f*h=0"
 shows "\<exists>c. g=[:c:]*h"
proof -
 have identity: "[:a:]*f*(h*pderiv g-g*pderiv h)=
   h*([:a:]*f*pderiv g-[:b:]*pderiv f*g)-
   g*([:a:]*f*pderiv h-[:b:]*pderiv f*h)"
   by (simp add: algebra_simps)
 have cancelled: "[:a:]*f*(h*pderiv g-g*pderiv h)=0"
   using identity assms(4,5) by simp
 have zero: "h*pderiv g-g*pderiv h=0"
   using cancelled assms(1,2) by simp
 have wronskian: "polynomial_wronskian g h=0"
   using zero unfolding polynomial_wronskian_def by (simp add: mult.commute)
 show ?thesis by (rule polynomial_wronskian_zero_scalar_ratio[OF assms(3) wronskian])
qed

lemma weighted_derivative_kernel_finrank_le_one:
 fixes S :: "complex poly set" and f :: "complex poly" and a b :: complex
 assumes "a\<noteq>0" "f\<noteq>0"
   "\<And>g. g\<in>S \<Longrightarrow> [:a:]*f*pderiv g-[:b:]*pderiv f*g=0"
 shows "complex_poly.dim S \<le> 1"
proof (cases "\<exists>h\<in>S. h\<noteq>0")
 case True
 then obtain h where h: "h\<in>S" "h\<noteq>0" by blast
 have subset: "S\<subseteq>complex_poly.span {h}"
 proof
   fix g assume g: "g\<in>S"
   obtain c where "g=[:c:]*h"
     using weighted_derivative_kernel_scalar_ratio[OF assms(1,2) h(2) assms(3)[OF g] assms(3)[OF h(1)]]
       by blast
   then have "g=smult c h" by simp
   then show "g\<in>complex_poly.span {h}"
     using complex_poly.span_scale[OF complex_poly.span_base[of h "{h}"], of c] by simp
 qed
 show ?thesis using complex_poly.dim_le_card[OF subset] by simp
next
 case False
 have subset: "S\<subseteq>complex_poly.span {0}"
   using False complex_poly.span_zero[of "{0}"] by auto
 show ?thesis using complex_poly.dim_le_card[OF subset] by simp
qed

lemma ramified_top_face_centralizer_finrank_le_one:
 fixes S :: "complex poly set"
 assumes "0<l" "0<rho" "P\<in>ramified_operator_algebra l" "P\<noteq>0"
   "ramified_weight_deg l rho sigma P\<noteq>0"
   "\<And>g. g\<in>S \<Longrightarrow>
     [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
       ramified_top_face_polynomial l rho sigma P*pderiv g -
     [:of_int n/(of_nat l*of_int rho):]*
       pderiv (ramified_top_face_polynomial l rho sigma P)*g=0"
 shows "complex_poly.dim S \<le> 1"
proof -
 have coefficient: "(of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho)::complex)\<noteq>0"
   using assms(1,2,5) by simp
 have face: "ramified_top_face_polynomial l rho sigma P\<noteq>0"
   by (rule ramified_top_face_polynomial_ne_zero[OF assms(1,3,2,4)])
 show ?thesis by (rule weighted_derivative_kernel_finrank_le_one[OF coefficient face assms(6)])
qed

section \<open>Ramified Face Root Multiplicity\<close>

text \<open>Root-multiplicity bounds on ramified face polynomials, preserving the
zero-polynomial convention via \<^const>\<open>rootMultiplicity\<close>.\<close>

lemma section6_rootMultiplicity_pow:
  "rootMultiplicity a (p^n) = n * rootMultiplicity a p"
  by (simp add: rootMultiplicity_eq_count_proots proots_power)

lemma face_rootMultiplicity_smult:
  assumes "c\<noteq>0"
  shows "rootMultiplicity a ([:c:]*p) = rootMultiplicity a p"
  using assms by (cases "p=0")
    (simp_all add: rootMultiplicity_eq_order order_smult)

lemma rootMultiplicity_dvd_of_coprime_power_ratio:
  fixes f g :: "complex poly" and A D n d :: nat
  assumes "0<A" "D*d=A*n" "coprime d n"
    "\<forall>a. D * rootMultiplicity a f = A * rootMultiplicity a g"
  shows "d dvd rootMultiplicity a f"
proof -
  have equation: "A * (n * rootMultiplicity a f) =
      A * (d * rootMultiplicity a g)"
  proof -
    have "A * (n * rootMultiplicity a f) = (D*d)*rootMultiplicity a f"
      by (simp only: assms(2) mult.assoc)
    also have "... = d * (D * rootMultiplicity a f)"
      by (simp add: mult_ac)
    also have "... = d * (A * rootMultiplicity a g)"
      using assms(4) by simp
    also have "... = A * (d * rootMultiplicity a g)"
      by (simp add: mult_ac)
    finally show ?thesis .
  qed
  have cancelled: "n * rootMultiplicity a f = d * rootMultiplicity a g"
    using equation assms(1) by simp
  have "d dvd rootMultiplicity a f * n"
    using cancelled by (simp add: mult.commute)
  then show ?thesis using assms(3)
    by (simp add: coprime_dvd_mult_left_iff)
qed

lemma ramified_exact_pair_top_face_rootMultiplicity_ratio:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0" "laurent_comp P Q-laurent_comp Q P=id"
    "0<ramified_weight_deg l rho sigma P" "0<ramified_weight_deg l rho sigma Q"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  shows "nat (ramified_weight_deg l rho sigma Q) *
      rootMultiplicity a (ramified_top_face_polynomial l rho sigma P) =
    nat (ramified_weight_deg l rho sigma P) *
      rootMultiplicity a (ramified_top_face_polynomial l rho sigma Q)"
proof -
  obtain c where cnz: "c\<noteq>0" and ratio:
    "ramified_top_face_polynomial l rho sigma P ^ nat (ramified_weight_deg l rho sigma Q)=
      [:c:] * ramified_top_face_polynomial l rho sigma Q ^ nat (ramified_weight_deg l rho sigma P)"
    using ramified_exact_pair_top_face_power_ratio[OF assms] by blast
  note roots = arg_cong[OF ratio, of "rootMultiplicity a"]
  show ?thesis using roots
    by (simp only: section6_rootMultiplicity_pow face_rootMultiplicity_smult[OF cnz])
qed

lemma ramified_exact_pair_top_face_rootMultiplicity_dvd:
  fixes n d :: nat
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0" "laurent_comp P Q-laurent_comp Q P=id"
    "0<ramified_weight_deg l rho sigma P" "0<ramified_weight_deg l rho sigma Q"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    "nat (ramified_weight_deg l rho sigma Q)*d = nat (ramified_weight_deg l rho sigma P)*n"
    "coprime d n"
  shows "d dvd rootMultiplicity a (ramified_top_face_polynomial l rho sigma P)"
proof -
  have positive: "0<nat (ramified_weight_deg l rho sigma P)" using assms(9) by simp
  have roots: "\<forall>z. nat (ramified_weight_deg l rho sigma Q) *
      rootMultiplicity z (ramified_top_face_polynomial l rho sigma P) =
    nat (ramified_weight_deg l rho sigma P) *
      rootMultiplicity z (ramified_top_face_polynomial l rho sigma Q)"
    using ramified_exact_pair_top_face_rootMultiplicity_ratio[OF assms(1-11)] by blast
  show ?thesis
    by (rule rootMultiplicity_dvd_of_coprime_power_ratio[OF positive assms(12,13) roots])
qed

section \<open>Ramified Mate Root Alignment\<close>

lemma ramified_exact_pair_top_face_degree_ratio:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0" "laurent_comp P Q-laurent_comp Q P=id"
    "0<ramified_weight_deg l rho sigma P" "0<ramified_weight_deg l rho sigma Q"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  shows "nat (ramified_weight_deg l rho sigma Q) *
      degree (ramified_top_face_polynomial l rho sigma P) =
    nat (ramified_weight_deg l rho sigma P) *
      degree (ramified_top_face_polynomial l rho sigma Q)"
proof -
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma Q"
  obtain c where cnz: "c\<noteq>0" and ratio:
    "?f ^ nat (ramified_weight_deg l rho sigma Q)=
      [:c:] * ?g ^ nat (ramified_weight_deg l rho sigma P)"
    using ramified_exact_pair_top_face_power_ratio[OF assms] by blast
  have fnz: "?f\<noteq>0"
    by (rule ramified_top_face_polynomial_ne_zero[OF assms(1,4,2,6)])
  have gnz: "?g\<noteq>0"
    by (rule ramified_top_face_polynomial_ne_zero[OF assms(1,5,2,7)])
  note degrees = arg_cong[OF ratio, of degree]
  show ?thesis using degrees cnz fnz gnz by (simp add: degree_power_eq)
qed

lemma ramified_exact_pair_full_degree_root_mate:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0" "laurent_comp P Q-laurent_comp Q P=id"
    "0<ramified_weight_deg l rho sigma P" "0<ramified_weight_deg l rho sigma Q"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=
      degree (ramified_top_face_polynomial l rho sigma P)"
  shows "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=
      degree (ramified_top_face_polynomial l rho sigma Q)"
proof -
  note roots = ramified_exact_pair_top_face_rootMultiplicity_ratio[OF assms(1-11), where a=c]
  note degrees = ramified_exact_pair_top_face_degree_ratio[OF assms(1-11)]
  have equal:
    "nat (ramified_weight_deg l rho sigma P) *
      rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=
    nat (ramified_weight_deg l rho sigma P) *
      degree (ramified_top_face_polynomial l rho sigma Q)"
    using roots degrees assms(12) by metis
  have positive: "0<nat (ramified_weight_deg l rho sigma P)" using assms(9) by simp
  show ?thesis using equal positive by simp
qed

lemma ramified_exact_pair_full_degree_root_mate_of_reverse_commutator:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0" "laurent_comp Q P-laurent_comp P Q=id"
    "0<ramified_weight_deg l rho sigma P" "0<ramified_weight_deg l rho sigma Q"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    "rootMultiplicity c (ramified_top_face_polynomial l rho sigma P)=
      degree (ramified_top_face_polynomial l rho sigma P)"
  shows "rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=
      degree (ramified_top_face_polynomial l rho sigma Q)"
proof -
  have threshold: "0<ramified_weight_deg l rho sigma Q+
      ramified_weight_deg l rho sigma P-int l*(rho+sigma)"
    using assms(11) by (simp add: add.commute)
  note roots = ramified_exact_pair_top_face_rootMultiplicity_ratio[
    OF assms(1,2,3,5,4,7,6,8,10,9) threshold, where a=c]
  note degrees = ramified_exact_pair_top_face_degree_ratio[
    OF assms(1,2,3,5,4,7,6,8,10,9) threshold]
  have equal:
    "nat (ramified_weight_deg l rho sigma P) *
      rootMultiplicity c (ramified_top_face_polynomial l rho sigma Q)=
    nat (ramified_weight_deg l rho sigma P) *
      degree (ramified_top_face_polynomial l rho sigma Q)"
    using roots degrees assms(12) by metis
  have positive: "0<nat (ramified_weight_deg l rho sigma P)" using assms(9) by simp
  show ?thesis using equal positive by simp
qed

end
