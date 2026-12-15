theory Ramified_First_Face_Poisson
  imports Ramified_Contraction_Reconstruction
begin

text \<open>Ramified first-face brackets, top pairs, canonical determinants, constant
endpoints, face start sums, leading Poisson brackets, and noncentralizing first
faces.\<close>

section \<open>Ramified First Face Bracket\<close>

lemma ramified_pbw_coeffs_atom_commutator_first_all:
  assumes "0<l" "0<n+m"
  shows "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)-
     laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) (n+m-1)=
    f*laurent_smult (of_nat n) (ramified_derivative l g)-
    g*laurent_smult (of_nat m) (ramified_derivative l f)"
proof (cases n)
  case (Suc k)
  have index: "Suc k+m-1=k+m" by presburger
  show ?thesis by (simp only: Suc index
    ramified_pbw_coeffs_atom_commutator_first_any_second[OF assms(1)])
next
  case 0
  obtain k where m: "m=Suc k" using assms(2) 0 by (cases m) auto
  have index: "0+Suc k-1=k" by presburger
  show ?thesis by (simp only: 0 m index
    ramified_pbw_coeffs_sub[OF assms(1)
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]
    ramified_algebra_comp[OF ramified_pbw_atom_carrier ramified_pbw_atom_carrier]]
    Poly_Mapping.lookup_minus ramified_pbw_coeffs_zero_positive_product_next[OF assms(1)]
    ramified_pbw_coeffs_positive_zero_product_next[OF assms(1)] of_nat_0
    laurent_smult_zero_scalar mult_zero_right)
qed

lemma ramified_pbw_coeffs_commutator_first_face_coefficient:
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
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 then Poly_Mapping.lookup
        (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n *
          laurent_smult (of_nat n) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m))-
         Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m *
          laurent_smult (of_nat m) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n))) v
      else 0)"
unfolding ramified_pbw_coeffs_commutator_double_sum[OF assms(1,4,5)] Poly_Mapping.lookup_sum
proof (rule sum.cong[OF refl]; rule sum.cong[OF refl])
  fix n m assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
  let ?f = "Poly_Mapping.lookup (ramified_pbw_coeffs l P) n"
  let ?g = "Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m"
  let ?h = "Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l ?f n) (ramified_pbw_atom l ?g m)-
     laurent_comp (ramified_pbw_atom l ?g m) (ramified_pbw_atom l ?f n))) j"
  show "Poly_Mapping.lookup ?h v=(if n+m=j+1 then Poly_Mapping.lookup
    (?f*laurent_smult (of_nat n) (ramified_derivative l ?g)-
     ?g*laurent_smult (of_nat m) (ramified_derivative l ?f)) v else 0)"
  proof (cases "n+m=j+1")
    case True
    have positive: "0<n+m" using True by presburger
    have index: "j=n+m-1" using True by presburger
    show ?thesis by (simp only: True refl if_True; subst index;
      simp only: ramified_pbw_coeffs_atom_commutator_first_all[OF assms(1) positive])
  next
    case False
    have zero: "Poly_Mapping.lookup ?h v=0"
    proof (cases "n+m\<le>j")
      case True
      show ?thesis
        by (simp only: ramified_pbw_coeffs_atom_commutator_zero_at_or_above[OF assms(1) True]
        Poly_Mapping.lookup_zero)
    next
      case lower: False
      have more: "j+2\<le>n+m" using False lower by presburger
      have contraction: "j+1\<le>n+m" using more by presburger
      show ?thesis
      proof (rule ccontr)
        assume "Poly_Mapping.lookup ?h v\<noteq>0"
        then have support: "v\<in>Poly_Mapping.keys ?h" by (simp add: Poly_Mapping.in_keys_iff)
        have defect: "rho*B n+int l*sigma*int n<A \<or> rho*C m+int l*sigma*int m<D \<or> j+2\<le>n+m"
          using more by simp
        have "ramified_weight l rho sigma (v,j)<A+D-int l*(rho+sigma)"
          by (rule ramified_pbw_coeffs_atom_commutator_below_first_of_defect_all[OF assms(1,2,3)
            assms(6)[OF n] assms(7)[OF m] contraction assms(8)[OF n] assms(9)[OF m] defect support])
        then show False using assms(10) by arith
      qed
    qed
    show ?thesis by (simp only: False if_False zero)
  qed
qed

section \<open>Ramified First Face Top Pairs\<close>

lemma ramified_first_face_atom_coeff_zero_of_lower_weight:
  assumes "0<l" "0<rho" "0<rho+sigma" "laurent_upper f B" "laurent_upper g C"
    "n+m=j+1" "rho*B+int l*sigma*int n\<le>A" "rho*C+int l*sigma*int m\<le>D"
    "rho*B+int l*sigma*int n<A \<or> rho*C+int l*sigma*int m<D"
    "A+D-int l*(rho+sigma)\<le>ramified_weight l rho sigma (v,j)"
  shows "Poly_Mapping.lookup (f*laurent_smult (of_nat n) (ramified_derivative l g)-
    g*laurent_smult (of_nat m) (ramified_derivative l f)) v=0"
proof (rule ccontr)
  assume nonzero: "Poly_Mapping.lookup (f*laurent_smult (of_nat n) (ramified_derivative l g)-
    g*laurent_smult (of_nat m) (ramified_derivative l f)) v\<noteq>0"
  have index: "j=n+m-1" and positive: "0<n+m" and contraction: "j+1\<le>n+m"
    using assms(6) by presburger+
  have support: "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l f n) (ramified_pbw_atom l g m)-
     laurent_comp (ramified_pbw_atom l g m) (ramified_pbw_atom l f n))) j)"
    using nonzero
      by (simp only: index ramified_pbw_coeffs_atom_commutator_first_all[OF assms(1) positive]
      Poly_Mapping.in_keys_iff; simp)
  have defect: "rho*B+int l*sigma*int n<A \<or> rho*C+int l*sigma*int m<D \<or> j+2\<le>n+m"
    using assms(9) by blast
  have "ramified_weight l rho sigma (v,j)<A+D-int l*(rho+sigma)"
    by (rule ramified_pbw_coeffs_atom_commutator_below_first_of_defect_all[OF assms(1,2,3,4,5)
      contraction assms(7,8) defect support])
  then show False using assms(10) by arith
qed

lemma ramified_pbw_coeffs_commutator_first_face_top_pairs:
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
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 \<and> rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D then Poly_Mapping.lookup
        (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n *
          laurent_smult (of_nat n) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m))-
         Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m *
          laurent_smult (of_nat m) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n))) v
      else 0)"
proof -
  have first_coefficient: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 then Poly_Mapping.lookup
        (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n *
          laurent_smult (of_nat n) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m))-
         Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m *
          laurent_smult (of_nat m) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n))) v
      else 0)"
    by (rule ramified_pbw_coeffs_commutator_first_face_coefficient[OF assms])
  have normalized: "    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 then Poly_Mapping.lookup
        (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n *
          laurent_smult (of_nat n) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m))-
         Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m *
          laurent_smult (of_nat m) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n))) v
      else 0)=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 \<and> rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D then Poly_Mapping.lookup
        (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n *
          laurent_smult (of_nat n) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m))-
         Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m *
          laurent_smult (of_nat m) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n))) v
      else 0)"
  proof (rule sum.cong[OF refl]; rule sum.cong[OF refl])
    fix n m assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
      and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
    let ?f = "Poly_Mapping.lookup (ramified_pbw_coeffs l P) n"
    let ?g = "Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m"
    let ?c = "Poly_Mapping.lookup (?f*laurent_smult (of_nat n) (ramified_derivative l ?g)-
      ?g*laurent_smult (of_nat m) (ramified_derivative l ?f)) v"
    show "(if n+m=j+1 then ?c else 0)=
      (if n+m=j+1 \<and> rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D then ?c else 0)"
    proof (cases "n+m=j+1")
      case False then show ?thesis by simp
    next
      case first: True
      show ?thesis
      proof (cases "rho*B n+int l*sigma*int n=A \<and> rho*C m+int l*sigma*int m=D")
        case True then show ?thesis using first by simp
      next
        case False
        have defect: "rho*B n+int l*sigma*int n<A \<or> rho*C m+int l*sigma*int m<D"
          using False assms(8)[OF n] assms(9)[OF m] by arith
        have zero: "?c=0"
          by (rule ramified_first_face_atom_coeff_zero_of_lower_weight[OF assms(1,2,3)
            assms(6)[OF n] assms(7)[OF m] first assms(8)[OF n] assms(9)[OF m] defect assms(10)])
        show ?thesis using first False zero by simp
      qed
    qed
  qed
  show ?thesis by (rule trans[OF first_coefficient normalized])
qed

section \<open>Ramified First Face Canonical\<close>

lemma ramified_pbw_coeffs_commutator_first_face_canonical:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)\<le>ramified_weight l rho sigma (v,j)"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 \<and> rho*ramified_pbw_top_laurent l P n+int l*sigma*int n=ramified_weight_deg l rho sigma P \<and> rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m=ramified_weight_deg l rho sigma Q then Poly_Mapping.lookup
        (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n *
          laurent_smult (of_nat n) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m))-
         Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m *
          laurent_smult (of_nat m) (ramified_derivative l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n))) v
      else 0)"
proof -
  have nonemptyP: "ramified_pbw_support l P\<noteq>{}"
    by (rule ramified_pbw_support_nonempty_of_ne_zero[OF assms(1,4,6)])
  have nonemptyQ: "ramified_pbw_support l Q\<noteq>{}"
    by (rule ramified_pbw_support_nonempty_of_ne_zero[OF assms(1,5,7)])
  obtain A N where boundP: "\<forall>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
    rho*ramified_pbw_top_laurent l P n+int l*sigma*int n\<le>A"
    and degreeP: "ramified_weight_deg l rho sigma P=A"
    using exists_ramified_canonical_face_endpoint[OF assms(2) nonemptyP, where sigma=sigma] by blast
  obtain D M where boundQ: "\<forall>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
    rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m\<le>D"
    and degreeQ: "ramified_weight_deg l rho sigma Q=D"
    using exists_ramified_canonical_face_endpoint[OF assms(2) nonemptyQ, where sigma=sigma] by blast
  have threshold: "A+D-int l*(rho+sigma)\<le>ramified_weight l rho sigma (v,j)"
    using assms(8) degreeP degreeQ by simp
  have uppersP: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
    laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (ramified_pbw_top_laurent l P n)"
    by (rule ramified_pbw_top_laurent_upper)
  have uppersQ: "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
    laurent_upper (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (ramified_pbw_top_laurent l Q m)"
    by (rule ramified_pbw_top_laurent_upper)
  have weightsP: "\<And>n. n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P) \<Longrightarrow>
    rho*ramified_pbw_top_laurent l P n+int l*sigma*int n\<le>A" using boundP by simp
  have weightsQ: "\<And>m. m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q) \<Longrightarrow>
    rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m\<le>D" using boundQ by simp
  show ?thesis using ramified_pbw_coeffs_commutator_first_face_top_pairs[OF assms(1,2,3,4,5)
    uppersP uppersQ weightsP weightsQ threshold] by (simp only: degreeP degreeQ)
qed

section \<open>Ramified First Face Determinant\<close>

lemma ramified_first_face_top_atom_determinant:
  assumes "0<l" "0<rho" "laurent_upper f B" "laurent_upper g C"
    "B\<in>Poly_Mapping.keys f" "C\<in>Poly_Mapping.keys g"
    "n+m=j+1" "rho*B+int l*sigma*int n=A" "rho*C+int l*sigma*int m=D"
    "ramified_weight l rho sigma (v,j)=A+D-int l*(rho+sigma)"
  shows "Poly_Mapping.lookup (f*laurent_smult (of_nat n) (ramified_derivative l g)-
    g*laurent_smult (of_nat m) (ramified_derivative l f)) v=
    ((of_nat n*of_int C-of_nat m*of_int B)/of_nat l::complex)*
      Poly_Mapping.lookup f B*Poly_Mapping.lookup g C"
proof -
  have cast: "int n+int m=int j+1" using assms(7) by presburger
  have castmul: "int l*sigma*(int n+int m)=int l*sigma*(int j+1)"
    by (simp only: cast)
  have scaled: "rho*v=rho*(B+C-int l)"
    using assms(8,9,10) castmul unfolding ramified_weight_def by (simp add: algebra_simps; arith)
  have coord: "v=B+C-int l" using scaled assms(2) by simp
  show ?thesis by (simp only: coord ramified_first_contraction_extremal_coeff[OF assms(3,4,5,6)])
qed

lemma ramified_pbw_coeffs_commutator_first_face_determinant:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 \<and> rho*ramified_pbw_top_laurent l P n+int l*sigma*int n=ramified_weight_deg l rho sigma P \<and> rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m=ramified_weight_deg l rho sigma Q then
        ((of_nat n*of_int (ramified_pbw_top_laurent l Q m)-of_nat m*of_int (ramified_pbw_top_laurent l P n))/of_nat l::complex)*
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (ramified_pbw_top_laurent l P n)*
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (ramified_pbw_top_laurent l Q m)
      else 0)"
proof -
  have threshold: "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)\<le>
    ramified_weight l rho sigma (v,j)" using assms(8) by simp
  show ?thesis
    unfolding ramified_pbw_coeffs_commutator_first_face_canonical[OF assms(1,2,3,4,5,6,7) threshold]
  proof (rule sum.cong[OF refl]; rule sum.cong[OF refl])
    fix n m assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
      and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
    let ?f = "Poly_Mapping.lookup (ramified_pbw_coeffs l P) n"
    let ?g = "Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m"
    let ?B = "ramified_pbw_top_laurent l P n"
    let ?C = "ramified_pbw_top_laurent l Q m"
    let ?first = "n+m=j+1 \<and> rho*?B+int l*sigma*int n=ramified_weight_deg l rho sigma P \<and>
      rho*?C+int l*sigma*int m=ramified_weight_deg l rho sigma Q"
    show "(if ?first then Poly_Mapping.lookup (?f*laurent_smult (of_nat n) (ramified_derivative l ?g)-
      ?g*laurent_smult (of_nat m) (ramified_derivative l ?f)) v else 0)=
      (if ?first then ((of_nat n*of_int ?C-of_nat m*of_int ?B)/of_nat l::complex)*
      Poly_Mapping.lookup ?f ?B*Poly_Mapping.lookup ?g ?C else 0)"
    proof (cases ?first)
      case False then show ?thesis by (simp only: False if_False)
    next
      case True
      have first: "n+m=j+1" and ptop: "rho*?B+int l*sigma*int n=ramified_weight_deg l rho sigma P"
        and qtop: "rho*?C+int l*sigma*int m=ramified_weight_deg l rho sigma Q"
          using True by simp_all
      have eq: "Poly_Mapping.lookup (?f*laurent_smult (of_nat n) (ramified_derivative l ?g)-
        ?g*laurent_smult (of_nat m) (ramified_derivative l ?f)) v=
        ((of_nat n*of_int ?C-of_nat m*of_int ?B)/of_nat l::complex)*Poly_Mapping.lookup ?f ?B*Poly_Mapping.lookup ?g ?C"
        by (rule ramified_first_face_top_atom_determinant[OF assms(1,2)
          ramified_pbw_top_laurent_upper ramified_pbw_top_laurent_upper
          ramified_pbw_top_laurent_mem[OF n] ramified_pbw_top_laurent_mem[OF m] first ptop qtop assms(8)])
      show ?thesis by (simp only: True if_True eq)
    qed
  qed
qed

section \<open>Ramified Constant Endpoint\<close>

lemma ramified_pbw_coeffs_one_coeff_support:
  assumes "0<l" "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l id) j)"
  shows "j=0 \<and> v=0"
  using assms(2) by (simp add: ramified_coeff_mul_one[symmetric]
    ramified_pbw_coeffs_coeff_mul[OF assms(1)] Poly_Mapping.lookup_single when_def
    Poly_Mapping.in_keys_iff Poly_Mapping.lookup_one split: if_splits)
lemma ramified_pbw_coeffs_one_coeff_at_origin:
  assumes "0<l"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l id) 0) 0=1"
  by (simp add: ramified_coeff_mul_one[symmetric] ramified_pbw_coeffs_coeff_mul[OF assms]
    Poly_Mapping.lookup_single)
lemma ramified_exact_pair_coeff_nonzero_iff_origin:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "laurent_comp P Q-laurent_comp Q P=id"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v\<noteq>0 \<longleftrightarrow> j=0 \<and> v=0"
proof
  assume nonzero: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v\<noteq>0"
  have "v\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l id) j)"
    using nonzero assms(4) by (simp add: Poly_Mapping.in_keys_iff)
  then show "j=0 \<and> v=0" by (rule ramified_pbw_coeffs_one_coeff_support[OF assms(1)])
next
  assume "j=0 \<and> v=0"
  then show "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v\<noteq>0"
    by (simp add: assms(4) ramified_pbw_coeffs_one_coeff_at_origin[OF assms(1)])
qed
lemma ramified_exact_pair_determinant_nonzero_iff_origin:
  assumes "0<l" "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "laurent_comp P Q-laurent_comp Q P=id" "a\<noteq>(0::complex)" "b\<noteq>0"
    "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp P Q-laurent_comp Q P)) j) v=d*a*b"
  shows "d\<noteq>0 \<longleftrightarrow> j=0 \<and> v=0"
  using ramified_exact_pair_coeff_nonzero_iff_origin[OF assms(1,2,3,4), where j=j and v=v]
    assms(5,6,7) by auto

section \<open>Ramified Face Start Sum\<close>

lemma ramifiedPBWCoeffs_face_start_extremal:
 fixes P Q::laurent_operator and B C::"nat\<Rightarrow>int"
 assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and N: "Suc n\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 and M: "m\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q)"
 and BP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
   laurent_upper (Poly_Mapping.lookup(ramified_pbw_coeffs l P) a) (B a)"
 and CQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
   laurent_upper (Poly_Mapping.lookup(ramified_pbw_coeffs l Q) b) (C b)"
 and upperP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
   rho*B a+int l*sigma*int a\<le>A"
 and upperQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
   rho*C b+int l*sigma*int b\<le>D"
 and minP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
   rho*B a+int l*sigma*int a=A \<Longrightarrow> Suc n\<le>a"
 and minQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
   rho*C b+int l*sigma*int b=D \<Longrightarrow> m\<le>b"
 and topP: "rho*B(Suc n)+int l*sigma*int(Suc n)=A"
 and topQ: "rho*C m+int l*sigma*int m=D"
 and fi: "B(Suc n)\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l P)(Suc n))"
 and gu: "C m\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l Q)m)"
 shows "Poly_Mapping.lookup (Poly_Mapping.lookup(ramified_pbw_coeffs l
   (laurent_comp P Q-laurent_comp Q P))(n+m))(B(Suc n)+C m-int l)=
   ((of_nat(Suc n)*of_int(C m)-of_nat m*of_int(B(Suc n)))/of_nat l::complex)*
   Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l P)(Suc n))(B(Suc n))*
   Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l Q)m)(C m)"
proof -
 let ?j="n+m" let ?v="B(Suc n)+C m-int l"
 let ?SP="Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 let ?SQ="Poly_Mapping.keys(ramified_pbw_coeffs l Q)"
 let ?f="\<lambda>a. Poly_Mapping.lookup(ramified_pbw_coeffs l P)a"
 let ?g="\<lambda>b. Poly_Mapping.lookup(ramified_pbw_coeffs l Q)b"
 let ?F="\<lambda>a b. if a+b=?j+1 \<and> rho*B a+int l*sigma*int a=A \<and>
   rho*C b+int l*sigma*int b=D then
   Poly_Mapping.lookup (?f a*laurent_smult(of_nat a)(ramified_derivative l (?g b))-
     ?g b*laurent_smult(of_nat b)(ramified_derivative l (?f a))) ?v else 0"
 have weight: "A+D-int l*(rho+sigma)\<le>ramified_weight l rho sigma(?v,?j)"
   using topP topQ by (simp add: ramified_weight_def algebra_simps)
 have full: "Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l
   (laurent_comp P Q-laurent_comp Q P))?j)?v=(\<Sum>a\<in>?SP.\<Sum>b\<in>?SQ.?F a b)"
   by (rule ramified_pbw_coeffs_commutator_first_face_top_pairs[OF
     l rho positive P Q BP CQ upperP upperQ weight])
 have unique: "a=Suc n \<and> b=m"
   if a: "a\<in>?SP" and b: "b\<in>?SQ"
   and first: "a+b=?j+1" and atop: "rho*B a+int l*sigma*int a=A"
   and btop: "rho*C b+int l*sigma*int b=D" for a b
   using minP[OF a atop] minQ[OF b btop] first by presburger
 have zero: "?F a b=0" if a: "a\<in>?SP" and b: "b\<in>?SQ"
   and neq: "a\<noteq>Suc n \<or> b\<noteq>m" for a b
 proof -
   have excluded: "\<not>(a+b=?j+1 \<and> rho*B a+int l*sigma*int a=A \<and>
      rho*C b+int l*sigma*int b=D)"
   proof
     assume condition: "a+b=?j+1 \<and> rho*B a+int l*sigma*int a=A \<and>
      rho*C b+int l*sigma*int b=D"
     have first: "a+b=?j+1" and atop: "rho*B a+int l*sigma*int a=A"
       and btop: "rho*C b+int l*sigma*int b=D" using condition by blast+
     have equal: "a=Suc n \<and>b=m" by (rule unique[OF a b first atop btop])
     show False using equal neq by blast
   qed
   show ?thesis by (simp only: excluded if_False)
 qed
 have innerZero: "(\<Sum>b\<in>?SQ-{m}.?F(Suc n)b)=0"
 proof (rule sum.neutral, intro ballI)
   fix b assume member: "b\<in>?SQ-{m}"
   have b: "b\<in>?SQ" and neq: "b\<noteq>m" using member by auto
   show "?F(Suc n)b=0" by (rule zero[OF N b]) (use neq in blast)
 qed
 have inner: "(\<Sum>b\<in>?SQ.?F(Suc n)b)=?F(Suc n)m"
   using sum.remove[OF Poly_Mapping.finite_keys M, of "?F(Suc n)"]
   by (simp only: innerZero add_0_right)
 have outerZero: "(\<Sum>a\<in>?SP-{Suc n}.\<Sum>b\<in>?SQ.?F a b)=0"
 proof (rule sum.neutral, intro ballI)
   fix a assume member: "a\<in>?SP-{Suc n}"
   have a: "a\<in>?SP" and neq: "a\<noteq>Suc n" using member by auto
   show "(\<Sum>b\<in>?SQ.?F a b)=0"
   proof (rule sum.neutral, intro ballI)
     fix b assume b: "b\<in>?SQ"
     show "?F a b=0" by (rule zero[OF a b]) (use neq in blast)
   qed
 qed
 have outer: "(\<Sum>a\<in>?SP.\<Sum>b\<in>?SQ.?F a b)=(\<Sum>b\<in>?SQ.?F(Suc n)b)"
   using sum.remove[OF Poly_Mapping.finite_keys N, of "\<lambda>a.\<Sum>b\<in>?SQ.?F a b"]
   by (simp only: outerZero add_0_right)
 have condition: "Suc n+m=?j+1 \<and> rho*B(Suc n)+int l*sigma*int(Suc n)=A \<and>
   rho*C m+int l*sigma*int m=D" using topP topQ by simp
 have selected: "?F(Suc n)m=Poly_Mapping.lookup
   (?f(Suc n)*laurent_smult(of_nat(Suc n))(ramified_derivative l (?g m))-
    ?g m*laurent_smult(of_nat m)(ramified_derivative l (?f(Suc n))))?v"
   by (simp only: condition simp_thms if_True)
 have atom: "Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l
   (laurent_comp(ramified_pbw_atom l (?f(Suc n))(Suc n))(ramified_pbw_atom l (?g m)m)-
    laurent_comp(ramified_pbw_atom l (?g m)m)(ramified_pbw_atom l (?f(Suc n))(Suc n))))?j)?v=
   ((of_nat(Suc n)*of_int(C m)-of_nat m*of_int(B(Suc n)))/of_nat l::complex)*
   Poly_Mapping.lookup(?f(Suc n))(B(Suc n))*Poly_Mapping.lookup(?g m)(C m)"
   by (rule ramified_pbw_coeffs_atom_commutator_first_extremal[OF l BP[OF N] CQ[OF M] fi gu])
 show ?thesis using full outer inner selected atom
   by (simp only: ramified_pbw_coeffs_atom_commutator_first_any_second[OF l])
qed

lemma ramified_exact_pair_face_start_nonparallel_iff_constant:
 fixes P Q::laurent_operator and B C::"nat\<Rightarrow>int"
 assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
 and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
 and comm: "laurent_comp P Q-laurent_comp Q P=id"
 and N: "Suc n\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P)"
 and M: "m\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q)"
 and BP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
   laurent_upper (Poly_Mapping.lookup(ramified_pbw_coeffs l P) a) (B a)"
 and CQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
   laurent_upper (Poly_Mapping.lookup(ramified_pbw_coeffs l Q) b) (C b)"
 and upperP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
   rho*B a+int l*sigma*int a\<le>A"
 and upperQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
   rho*C b+int l*sigma*int b\<le>D"
 and minP: "\<And>a. a\<in>Poly_Mapping.keys(ramified_pbw_coeffs l P) \<Longrightarrow>
   rho*B a+int l*sigma*int a=A \<Longrightarrow> Suc n\<le>a"
 and minQ: "\<And>b. b\<in>Poly_Mapping.keys(ramified_pbw_coeffs l Q) \<Longrightarrow>
   rho*C b+int l*sigma*int b=D \<Longrightarrow> m\<le>b"
 and topP: "rho*B(Suc n)+int l*sigma*int(Suc n)=A"
 and topQ: "rho*C m+int l*sigma*int m=D"
 and fi: "B(Suc n)\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l P)(Suc n))"
 and gu: "C m\<in>Poly_Mapping.keys(Poly_Mapping.lookup(ramified_pbw_coeffs l Q)m)"
 shows "(of_nat(Suc n)*of_int(C m)-of_nat m*of_int(B(Suc n))::complex)\<noteq>0
   \<longleftrightarrow> n+m=0 \<and> B(Suc n)+C m=int l"
proof -
 let ?det="of_nat(Suc n)*of_int(C m)-of_nat m*of_int(B(Suc n))::complex"
 let ?a="Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l P)(Suc n))(B(Suc n))"
 let ?b="Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l Q)m)(C m)"
 have coefficient: "Poly_Mapping.lookup(Poly_Mapping.lookup(ramified_pbw_coeffs l
   (laurent_comp P Q-laurent_comp Q P))(n+m))(B(Suc n)+C m-int l)=
   (?det/of_nat l)*?a*?b"
   by (rule ramifiedPBWCoeffs_face_start_extremal[OF l rho positive P Q N M BP CQ
     upperP upperQ minP minQ topP topQ fi gu])
 have anz: "?a\<noteq>0" and bnz: "?b\<noteq>0" using fi gu by (simp_all add: Poly_Mapping.in_keys_iff)
 have origin: "?det/of_nat l\<noteq>0 \<longleftrightarrow> n+m=0 \<and> B(Suc n)+C m-int l=0"
   by (rule ramified_exact_pair_determinant_nonzero_iff_origin[OF l P Q comm anz bnz coefficient])
 have lnz: "(of_nat l::complex)\<noteq>0" using l by simp
 show ?thesis using origin lnz by simp
qed

section \<open>Ramified First Face Exact\<close>

lemma ramified_exact_pair_first_face_determinant_zero:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "laurent_comp P Q-laurent_comp Q P=id"
    "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    "0<ramified_weight l rho sigma (v,j)"
  shows "(\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
     \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 \<and> rho*ramified_pbw_top_laurent l P n+int l*sigma*int n=ramified_weight_deg l rho sigma P \<and> rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m=ramified_weight_deg l rho sigma Q then
        ((of_nat n*of_int (ramified_pbw_top_laurent l Q m)-of_nat m*of_int (ramified_pbw_top_laurent l P n))/of_nat l::complex)*
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (ramified_pbw_top_laurent l P n)*
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (ramified_pbw_top_laurent l Q m)
      else 0)=0"
proof -
  note determinant = ramified_pbw_coeffs_commutator_first_face_determinant[OF assms(1,2,3,4,5,6,7,9)]
  have zero: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=0"
  proof (rule ccontr)
    assume nonzero: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp P Q-laurent_comp Q P)) j) v\<noteq>0"
    have origin: "j=0 \<and> v=0"
      using ramified_exact_pair_coeff_nonzero_iff_origin[OF assms(1,4,5,8)] nonzero by simp
    then show False using assms(10) by (simp add: ramified_weight_def)
  qed
  show ?thesis using determinant zero by simp
qed

section \<open>Ramified Polynomial Bracket\<close>

lemma polynomial_pderiv_finite_sum:
  "pderiv (\<Sum>n\<in>S. F n::complex poly)=(\<Sum>n\<in>S. pderiv (F n))"
  by (rule poly_eqI) (simp add: coeff_pderiv coeff_sum sum_distrib_left)
lemma polynomial_derivative_atom_coeff:
  "coeff ([:alpha:]*(pderiv (monom a n)*monom b m)::complex poly) j=
    (if n+m=j+1 then alpha*of_nat n*a*b else 0)"
proof (cases n)
  case 0 then show ?thesis by (simp add: pderiv_monom)
next
  case (Suc k)
  show ?thesis
  proof (cases "Suc k+m=j+1")
    case True
    have index: "k+m=j" using True by presburger
    show ?thesis using True
      by (simp add: Suc pderiv_monom mult_monom coeff_monom index algebra_simps)
  next
    case False
    have index: "k+m\<noteq>j" using False by presburger
    show ?thesis using False
      by (simp add: Suc pderiv_monom mult_monom coeff_monom index algebra_simps)
  qed
qed
lemma polynomial_derivative_bracket_coeff_support_pairs:
  "coeff ([:alpha:]*(pderiv f*g)-[:beta:]*(f*pderiv g)::complex poly) j=
    (\<Sum>n\<in>polynomial_support f. \<Sum>m\<in>polynomial_support g.
      if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)"
proof -
  let ?S = "polynomial_support f"
  let ?U = "polynomial_support g"
  have left: "[:alpha:]*(pderiv f*g)=
    (\<Sum>n\<in>?S. \<Sum>m\<in>?U. [:alpha:]*(pderiv (monom (coeff f n) n)*monom (coeff g m) m))"
  proof -
    have derivative: "pderiv f=(\<Sum>n\<in>?S. pderiv (monom (coeff f n) n))"
      using arg_cong[OF polynomial_support_expansion[of f], where f=pderiv]
      by (simp only: polynomial_pderiv_finite_sum)
    show ?thesis by (subst derivative; subst (1) polynomial_support_expansion[of g])
      (simp only: sum_distrib_left sum_distrib_right; rule sum.swap)
  qed
  have right: "[:beta:]*(f*pderiv g)=
    (\<Sum>n\<in>?S. \<Sum>m\<in>?U. [:beta:]*(monom (coeff f n) n*pderiv (monom (coeff g m) m)))"
  proof -
    have derivative: "pderiv g=(\<Sum>m\<in>?U. pderiv (monom (coeff g m) m))"
      using arg_cong[OF polynomial_support_expansion[of g], where f=pderiv]
      by (simp only: polynomial_pderiv_finite_sum)
    show ?thesis by (subst derivative; subst (1) polynomial_support_expansion[of f])
      (simp only: sum_distrib_left sum_distrib_right; rule sum.swap)
  qed
  have normalized:
    "(\<Sum>n\<in>?S. \<Sum>m\<in>?U.
      coeff ([:alpha:]*(pderiv (monom (coeff f n) n)*monom (coeff g m) m)) j-
      coeff ([:beta:]*(monom (coeff f n) n*pderiv (monom (coeff g m) m))) j)=
    (\<Sum>n\<in>?S. \<Sum>m\<in>?U.
      if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)"
  proof (rule sum.cong[OF refl], rule sum.cong[OF refl])
    fix n m
    show "coeff ([:alpha:]*(pderiv (monom (coeff f n) n)*monom (coeff g m) m)) j-
      coeff ([:beta:]*(monom (coeff f n) n*pderiv (monom (coeff g m) m))) j=
      (if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)"
      by (simp only: mult.commute[of "monom (coeff f n) n" "pderiv (monom (coeff g m) m)"]
        polynomial_derivative_atom_coeff; simp add: add.commute algebra_simps)
  qed
  show ?thesis
    by (simp only: left right coeff_diff coeff_sum sum_subtractf[symmetric]; rule normalized)
qed
lemma ramified_top_pair_determinant_weight_formula:
  assumes "0<l" "0<rho" "rho*B+int l*sigma*int n=A" "rho*C+int l*sigma*int m=D"
  shows "((of_nat n*of_int C-of_nat m*of_int B)/of_nat l::complex)=
    (of_nat n*of_int D-of_nat m*of_int A)/(of_nat l*of_int rho)"
proof -
  have p: "int m*(rho*B+int l*sigma*int n)=int m*A" using assms(3) by simp
  have q: "int n*(rho*C+int l*sigma*int m)=int n*D" using assms(4) by simp
  have integer: "(int n*C-int m*B)*rho=int n*D-int m*A"
    using p q by (simp add: algebra_simps; arith)
  have complex: "(of_nat n*of_int C-of_nat m*of_int B)*of_int rho=
    (of_nat n*of_int D-of_nat m*of_int A::complex)"
    using arg_cong[OF integer, where f="of_int::int\<Rightarrow>complex"] by simp
  have nonzero: "(of_int rho::complex)\<noteq>0" using assms(2) by simp
  show ?thesis by (subst complex[symmetric])
    (rule nonzero_mult_divide_mult_cancel_right[symmetric, OF nonzero])
qed

lemma polynomial_derivative_bracket_coeff_finite_sets:
  assumes "finite S" "finite U" "polynomial_support f\<subseteq>S" "polynomial_support g\<subseteq>U"
  shows "coeff ([:alpha:]*(pderiv f*g)-[:beta:]*(f*pderiv g)::complex poly) j=
    (\<Sum>n\<in>S. \<Sum>m\<in>U.
      if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)"
proof -
  have extended:
    "(\<Sum>n\<in>polynomial_support f. \<Sum>m\<in>polynomial_support g.
      if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)=
    (\<Sum>n\<in>S. \<Sum>m\<in>U.
      if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)"
  proof (rule sum.mono_neutral_cong_left[OF assms(1,3)])
    show "\<forall>n\<in>S-polynomial_support f.
      (\<Sum>m\<in>U. if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)=0"
    proof (intro ballI)
      fix n assume "n\<in>S-polynomial_support f"
      then have zero: "coeff f n=0" by (auto simp: polynomial_support_def)
      show "(\<Sum>m\<in>U. if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)=0"
        by (intro sum.neutral ballI) (simp add: zero)
    qed
  next
    fix n assume "n\<in>polynomial_support f"
    show "(\<Sum>m\<in>polynomial_support g.
      if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)=
      (\<Sum>m\<in>U. if n+m=j+1 then (alpha*of_nat n-beta*of_nat m)*coeff f n*coeff g m else 0)"
      by (rule sum.mono_neutral_cong_left[OF assms(2,4)]) (auto simp: polynomial_support_def)
  qed
  show ?thesis
    by (simp only: polynomial_derivative_bracket_coeff_support_pairs; rule extended)
qed

section \<open>Ramified Leading Poisson\<close>

lemma ramified_commutator_first_face_polynomial_bracket:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  shows "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=
    coeff ([:of_int (ramified_weight_deg l rho sigma Q)/(of_nat l*of_int rho):]*
      (pderiv (ramified_top_face_polynomial l rho sigma P)*ramified_top_face_polynomial l rho sigma Q)-
      [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
      (ramified_top_face_polynomial l rho sigma P*pderiv (ramified_top_face_polynomial l rho sigma Q))) j"
proof -
  have supportP: "polynomial_support (ramified_top_face_polynomial l rho sigma P)\<subseteq>
    Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    by (auto simp: ramified_top_face_polynomial_support)
  have supportQ: "polynomial_support (ramified_top_face_polynomial l rho sigma Q)\<subseteq>
    Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
    by (auto simp: ramified_top_face_polynomial_support)
  have normalized:
    "(\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
      \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 \<and>
        rho*ramified_pbw_top_laurent l P n+int l*sigma*int n=ramified_weight_deg l rho sigma P \<and>
        rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m=ramified_weight_deg l rho sigma Q
      then ((of_nat n*of_int (ramified_pbw_top_laurent l Q m)-
        of_nat m*of_int (ramified_pbw_top_laurent l P n))/of_nat l::complex)*
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) (ramified_pbw_top_laurent l P n)*
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) (ramified_pbw_top_laurent l Q m)
      else 0)=
    (\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
      \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
      if n+m=j+1 then
        (of_int (ramified_weight_deg l rho sigma Q)/(of_nat l*of_int rho)*of_nat n-
         of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho)*of_nat m)*
        coeff (ramified_top_face_polynomial l rho sigma P) n*
        coeff (ramified_top_face_polynomial l rho sigma Q) m else 0)"
  proof (rule sum.cong[OF refl], rule sum.cong[OF refl])
    fix n m assume n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
      and m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)"
    let ?B = "ramified_pbw_top_laurent l P n"
    let ?C = "ramified_pbw_top_laurent l Q m"
    let ?A = "ramified_weight_deg l rho sigma P"
    let ?D = "ramified_weight_deg l rho sigma Q"
    let ?den = "of_nat l*of_int rho::complex"
    let ?f = "ramified_top_face_polynomial l rho sigma P"
    let ?g = "ramified_top_face_polynomial l rho sigma Q"
    let ?a = "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) ?B"
    let ?b = "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) ?C"
    show "(if n+m=j+1 \<and> rho*?B+int l*sigma*int n=?A \<and> rho*?C+int l*sigma*int m=?D
      then ((of_nat n*of_int ?C-of_nat m*of_int ?B)/of_nat l::complex)*?a*?b else 0)=
      (if n+m=j+1 then (of_int ?D/?den*of_nat n-of_int ?A/?den*of_nat m)*coeff ?f n*coeff ?g m else 0)"
    proof (cases "rho*?B+int l*sigma*int n=?A \<and> rho*?C+int l*sigma*int m=?D")
      case False
      show ?thesis using False n m
        by (auto simp: ramified_top_face_polynomial_coeff ramified_pbw_coeff_def)
    next
      case True
      have topP: "rho*?B+int l*sigma*int n=?A" and topQ: "rho*?C+int l*sigma*int m=?D"
        using True by simp_all
      have determinant: "((of_nat n*of_int ?C-of_nat m*of_int ?B)/of_nat l::complex)=
        (of_nat n*of_int ?D-of_nat m*of_int ?A)/?den"
        by (rule ramified_top_pair_determinant_weight_formula[OF assms(1,2) topP topQ])
      show ?thesis
        by (simp only: determinant; simp add: topP topQ n m ramified_top_face_polynomial_coeff
        ramified_pbw_coeff_def divide_inverse algebra_simps)
    qed
  qed
  show ?thesis
    by (simp only: ramified_pbw_coeffs_commutator_first_face_determinant[OF assms]
      polynomial_derivative_bracket_coeff_finite_sets[OF Poly_Mapping.finite_keys Poly_Mapping.finite_keys supportP supportQ];
      rule normalized)
qed
lemma ramified_exact_pair_first_face_polynomial_bracket_zero:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "laurent_comp P Q-laurent_comp Q P=id"
    "ramified_weight l rho sigma (v,j)=ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    "0<ramified_weight l rho sigma (v,j)"
  shows "coeff ([:of_int (ramified_weight_deg l rho sigma Q)/(of_nat l*of_int rho):]*
      (pderiv (ramified_top_face_polynomial l rho sigma P)*ramified_top_face_polynomial l rho sigma Q)-
      [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
      (ramified_top_face_polynomial l rho sigma P*pderiv (ramified_top_face_polynomial l rho sigma Q))) j=0"
proof -
  have zero: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp P Q-laurent_comp Q P)) j) v=0"
  proof (rule ccontr)
    assume nonzero: "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp P Q-laurent_comp Q P)) j) v\<noteq>0"
    have origin: "j=0 \<and> v=0"
      using ramified_exact_pair_coeff_nonzero_iff_origin[OF assms(1,4,5,8)] nonzero by simp
    then show False using assms(10) by (simp add: ramified_weight_def)
  qed
  show ?thesis
    using zero ramified_commutator_first_face_polynomial_bracket[OF assms(1,2,3,4,5,6,7,9)] by simp
qed

section \<open>Ramified Leading Poisson Zero\<close>

lemma ramified_exact_pair_top_face_bracket_eq_zero:
  assumes "0<l" "0<rho" "0<rho+sigma"
    "P\<in>ramified_operator_algebra l" "Q\<in>ramified_operator_algebra l"
    "P\<noteq>0" "Q\<noteq>0"
    "laurent_comp P Q-laurent_comp Q P=id"
    "0<ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  shows "([:of_int (ramified_weight_deg l rho sigma Q)/(of_nat l*of_int rho):]*
      (pderiv (ramified_top_face_polynomial l rho sigma P)*ramified_top_face_polynomial l rho sigma Q)-
      [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
      (ramified_top_face_polynomial l rho sigma P*pderiv (ramified_top_face_polynomial l rho sigma Q)))=0"
proof (rule poly_eqI)
  fix j
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma Q"
  let ?A = "ramified_weight_deg l rho sigma P"
  let ?D = "ramified_weight_deg l rho sigma Q"
  let ?den = "of_nat l*of_int rho::complex"
  let ?H = "[:of_int ?D/?den:]*(pderiv ?f*?g)-[:of_int ?A/?den:]*(?f*pderiv ?g)"
  have coefficient_zero: "coeff ?H j=0"
  proof (rule ccontr)
    assume nonzero: "coeff ?H j\<noteq>0"
    let ?F = "\<lambda>n m. if n+m=j+1 then (of_int ?D/?den*of_nat n-of_int ?A/?den*of_nat m)*coeff ?f n*coeff ?g m else 0"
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
    have positive: "0<ramified_weight l rho sigma (?v,j)" using assms(9) weight by simp
    have zero: "coeff ?H j=0"
      by (rule ramified_exact_pair_first_face_polynomial_bracket_zero[OF assms(1,2,3,4,5,6,7,8) weight positive])
    show False using zero nonzero by contradiction
  qed
  show "coeff ?H j=coeff 0 j" using coefficient_zero by (simp only: coeff_0)
qed

section \<open>Ramified Commutator First Weight\<close>

lemma ramified_commutator_support_first_weight_upper:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
    and supported: "(i,j)\<in>ramified_pbw_support l (laurent_comp P Q-laurent_comp Q P)"
  shows "ramified_weight l rho sigma (i,j)\<le>
    ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
proof -
  have Pc: "ramified_pbw_support l P\<noteq>{}"
    by (rule ramified_pbw_support_nonempty_of_ne_zero[OF l P Pnz])
  have Qc: "ramified_pbw_support l Q\<noteq>{}"
    by (rule ramified_pbw_support_nonempty_of_ne_zero[OF l Q Qnz])
  obtain A N where boundP: "\<forall>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
    rho*ramified_pbw_top_laurent l P n+int l*sigma*int n\<le>A"
    and degreeP: "ramified_weight_deg l rho sigma P=A"
    using exists_ramified_canonical_face_endpoint[OF rho Pc, where sigma=sigma] by blast
  obtain D M where boundQ: "\<forall>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q).
    rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m\<le>D"
    and degreeQ: "ramified_weight_deg l rho sigma Q=D"
    using exists_ramified_canonical_face_endpoint[OF rho Qc, where sigma=sigma] by blast
  have commcarrier: "laurent_comp P Q-laurent_comp Q P\<in>ramified_operator_algebra l"
    by (intro ramified_algebra_diff ramified_algebra_comp P Q)
  have coeffnz: "ramified_pbw_coeff l (laurent_comp P Q-laurent_comp Q P) i j\<noteq>0"
    using supported ramified_pbw_support_mem_iff[OF l commcarrier] by blast
  let ?T = "\<lambda>n m. Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n)
      (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)-
     laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)
      (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n))) j) i"
  have sum_nonzero: "(\<Sum>n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P).
    \<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q). ?T n m)\<noteq>0"
    using coeffnz
      by (simp only: ramified_pbw_coeff_def ramified_pbw_coeffs_commutator_double_sum[OF l P Q]
          Poly_Mapping.lookup_sum; simp)
  obtain n where n: "n\<in>Poly_Mapping.keys (ramified_pbw_coeffs l P)"
    and inner: "(\<Sum>m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q). ?T n m)\<noteq>0"
    using sum_nonzero by (rule sum.not_neutral_contains_not_neutral)
  obtain m where m: "m\<in>Poly_Mapping.keys (ramified_pbw_coeffs l Q)" and summand: "?T n m\<noteq>0"
    using inner by (rule sum.not_neutral_contains_not_neutral)
  have contraction: "j+1\<le>n+m"
  proof (rule ccontr)
    assume "\<not>j+1\<le>n+m" then have high: "n+m\<le>j" by arith
    have zero: "Poly_Mapping.lookup (ramified_pbw_coeffs l
      (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n)
        (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)-
       laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)
        (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n))) j=0"
      by (rule ramified_pbw_coeffs_atom_commutator_zero_at_or_above[OF l high])
    show False using summand by (simp only: zero Poly_Mapping.lookup_zero; simp)
  qed
  have key: "i\<in>Poly_Mapping.keys (Poly_Mapping.lookup (ramified_pbw_coeffs l
    (laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n)
      (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)-
     laurent_comp (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) m) m)
      (ramified_pbw_atom l (Poly_Mapping.lookup (ramified_pbw_coeffs l P) n) n))) j)"
    using summand by (simp only: Poly_Mapping.in_keys_iff; simp)
  note atom = ramified_pbw_coeffs_atom_commutator_weight_upper_all[OF l rho
    ramified_pbw_top_laurent_upper[where T=P and j=n] ramified_pbw_top_laurent_upper[where T=Q and j=m] key, where sigma=sigma]
  have pb: "rho*ramified_pbw_top_laurent l P n+int l*sigma*int n\<le>A" using boundP n by blast
  have qb: "rho*ramified_pbw_top_laurent l Q m+int l*sigma*int m\<le>D" using boundQ m by blast
  have index: "1\<le>int n+int m-int j" using contraction by presburger
  have scalar: "0<int l*(rho+sigma)" using l positive by simp
  have defect: "int l*(rho+sigma)\<le>int l*(rho+sigma)*(int n+int m-int j)"
    using mult_left_mono[OF index, of "int l*(rho+sigma)"] scalar by simp
  have sum_bound: "rho*(ramified_pbw_top_laurent l P n+ramified_pbw_top_laurent l Q m)+
    int l*sigma*(int n+int m)\<le>A+D"
    using pb qb by (simp only: distrib_left; arith)
  show ?thesis using atom sum_bound defect by (simp only: degreeP degreeQ; arith)
qed

section \<open>Ramified Noncentralizing First Face\<close>

definition ramified_face_bracket where
  "ramified_face_bracket l rho sigma P Q=
    [:of_int (ramified_weight_deg l rho sigma Q)/(of_nat l*of_int rho):]*
      (pderiv (ramified_top_face_polynomial l rho sigma P)*ramified_top_face_polynomial l rho sigma Q)-
    [:of_int (ramified_weight_deg l rho sigma P)/(of_nat l*of_int rho):]*
      (ramified_top_face_polynomial l rho sigma P*pderiv (ramified_top_face_polynomial l rho sigma Q))"

lemma ramified_nonzero_first_bracket_attained:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
    and bracket: "ramified_face_bracket l rho sigma P Q\<noteq>0"
  shows "\<exists>p\<in>ramified_pbw_support l (laurent_comp P Q-laurent_comp Q P).
    ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P+
      ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
proof -
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma Q"
  let ?A = "ramified_weight_deg l rho sigma P"
  let ?D = "ramified_weight_deg l rho sigma Q"
  let ?den = "of_nat l*of_int rho::complex"
  let ?H = "[:of_int ?D/?den:]*(pderiv ?f*?g)-[:of_int ?A/?den:]*(?f*pderiv ?g)"
  have Hnz: "?H\<noteq>0" using bracket by (simp only: ramified_face_bracket_def; simp)
  have exists: "\<exists>j. coeff ?H j\<noteq>0"
  proof (rule ccontr)
    assume "\<not>(\<exists>j. coeff ?H j\<noteq>0)"
    then have zero: "coeff ?H j=0" for j by blast
    have "?H=0" by (rule poly_eqI) (simp only: zero coeff_0)
    then show False using Hnz by contradiction
  qed
  obtain j where nonzero: "coeff ?H j\<noteq>0" using exists by blast
    let ?F = "\<lambda>n m. if n+m=j+1 then (of_int ?D/?den*of_nat n-of_int ?A/?den*of_nat m)*coeff ?f n*coeff ?g m else 0"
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

  have commcarrier: "laurent_comp P Q-laurent_comp Q P\<in>ramified_operator_algebra l"
    by (intro ramified_algebra_diff ramified_algebra_comp P Q)
  have equality: "ramified_pbw_coeff l (laurent_comp P Q-laurent_comp Q P) ?v j=coeff ?H j"
    using ramified_commutator_first_face_polynomial_bracket[OF l rho positive P Q Pnz Qnz weight]
    by (simp only: ramified_pbw_coeff_def)
  have coeffnz: "ramified_pbw_coeff l (laurent_comp P Q-laurent_comp Q P) ?v j\<noteq>0"
    by (subst equality; rule nonzero)
  have support: "(?v,j)\<in>ramified_pbw_support l (laurent_comp P Q-laurent_comp Q P)"
    using coeffnz ramified_pbw_support_mem_iff[OF l commcarrier] by blast
  show ?thesis by (intro bexI[of _ "(?v,j)"] weight support)
qed

lemma ramified_noncentralizing_commutator_weight:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
    and bracket: "ramified_face_bracket l rho sigma P Q\<noteq>0"
  shows "ramified_weight_deg l rho sigma (laurent_comp P Q-laurent_comp Q P)=
    ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
proof (rule ramified_weight_deg_eq_of_attained_upper)
  show "\<exists>p\<in>ramified_pbw_support l (laurent_comp P Q-laurent_comp Q P).
    ramified_weight l rho sigma p=ramified_weight_deg l rho sigma P+
      ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    by (rule ramified_nonzero_first_bracket_attained[OF l rho positive P Q Pnz Qnz bracket])
  show "\<forall>p\<in>ramified_pbw_support l (laurent_comp P Q-laurent_comp Q P).
    ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P+
      ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  proof (intro ballI)
    fix p assume p: "p\<in>ramified_pbw_support l (laurent_comp P Q-laurent_comp Q P)"
    obtain i j where ij: "p=(i,j)" by (cases p) auto
    show "ramified_weight l rho sigma p\<le>ramified_weight_deg l rho sigma P+
      ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
      by (simp only: ij;
          rule ramified_commutator_support_first_weight_upper[OF l rho positive P Q Pnz Qnz])
        (use p in \<open>simp only: ij\<close>)
  qed
qed

end
