theory Positive_Shear_Descent
  imports Polynomial_Cut_Companion Negative_Face_Adjacency Wronskian_Root_Orders
    Ordered_Crossing_Ratios Diagonal_Binomial_Dispatch Positive_Fourier_Rectangle
    Poisson_Bracket_Structure
begin

text \<open>Positive cut root budgets, binomial reconstruction, shear monomial faces, descent
invariants, finite descent, and mass bounds.\<close>

section \<open>GGV Diagonal Root Budget\<close>

text \<open>Diagonal root-budget bounds assembled from the preliminary companion theorem
for minimal counterexample pairs.\<close>

lemma polynomialRamified_diagonal_topFace_natDegree_le:
 fixes T::"complex poly_operator" and n::nat
 assumes T: "T\<in>weyl_algebra"
   and weight: "ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 T)=int n"
 shows "degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 T))\<le>n"
proof -
 have one: "0<(1::nat)" by simp
 have rho: "0<(1::int)" by simp
 have divides: "(1::int) dvd int(1::nat)" by simp
 have degree: "v_degree 1 1 T=int n"
   using weight by (simp only: polynomial_ramified_lift_weight_degree[OF one T]; simp)
 have face: "ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 T)=cut_poly 1 1 T"
   by (rule polynomial_ramified_lift_top_face[OF one T rho divides])
 show ?thesis by (simp only: face; rule diagonal_cut_natDegree_le[OF degree])
qed

lemma preliminary_diagonal_cut_distinct_roots_le_two:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 shows "card(set_mset(proots(cut_poly 1 1 P)))\<le>2"
proof -
 have one: "0<(1::nat)" by simp
 have rho: "0<(1::int)" by simp
 have sum: "0<(1::int)+1" by simp
 have divides: "(1::int) dvd int(1::nat)" by simp
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 obtain T where T: "T\<in>weyl_algebra" and Tnz: "T\<noteq>0"
   and Tweight: "ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 T)=int 1*(1+1)"
   and degree: "ramified_weight_deg 1 1 1
    (laurent_comp (polynomial_ramified_lift 1 P)(polynomial_ramified_lift 1 T)-
      laurent_comp (polynomial_ramified_lift 1 T)(polynomial_ramified_lift 1 P))=
    ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 P)"
   and face: "ramified_top_face_polynomial 1 1 1
    (laurent_comp (polynomial_ramified_lift 1 P)(polynomial_ramified_lift 1 T)-
      laurent_comp (polynomial_ramified_lift 1 T)(polynomial_ramified_lift 1 P))=
    ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 P)"
   using preliminary_companion_has_polynomial_cut_witness[OF source one pair direction rho divides]
     by blast
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have Ppos: "0<v_degree 1 1 P" by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Pnz: "P\<noteq>0" using Ppos by auto
 have LPnz: "polynomial_ramified_lift 1 P\<noteq>0"
   using polynomial_ramified_lift_injective[OF one P, where Q=0] Pnz
   by (auto simp: weyl_algebra_def)
 have LTnz: "polynomial_ramified_lift 1 T\<noteq>0"
   using polynomial_ramified_lift_injective[OF one T, where Q=0] Tnz
   by (auto simp: weyl_algebra_def)
 have budget: "card(set_mset(proots(ramified_top_face_polynomial 1 1 1
   (polynomial_ramified_lift 1 P))))\<le>degree(ramified_top_face_polynomial 1 1 1
   (-polynomial_ramified_lift 1 T))"
   by (rule ramified_source_companion_top_face_root_count[OF one rho sum
     polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier LPnz LTnz degree face Tweight])
 have negT: "-T\<in>weyl_algebra"
   using op_adjoin.diff[OF op_adjoin_zero T[unfolded weyl_algebra_def]]
     by (simp add: weyl_algebra_def)
 have negative_lift: "polynomial_ramified_lift 1 (-T)= -polynomial_ramified_lift 1 T"
   using polynomial_ramified_lift_diff[OF one, where P=0 and Q=T] T
   by (simp add: weyl_algebra_def)
 have negative_weight: "ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 (-T))=int(2::nat)"
   by (simp only: negative_lift ramifiedWeightDeg_neg[OF one polynomial_ramified_lift_carrier]
       Tweight; simp)
 have bound: "degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 (-T)))\<le>2"
   by (rule polynomialRamified_diagonal_topFace_natDegree_le[OF negT negative_weight])
 have actual_face:
   "ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 P)=cut_poly 1 1 P"
   by (rule polynomial_ramified_lift_top_face[OF one P rho divides])
 have actual_budget: "card(set_mset(proots(cut_poly 1 1 P)))\<le>
   degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 (-T)))"
   using budget by (simp only: actual_face negative_lift)
 show ?thesis by (rule order_trans[OF actual_budget bound])
qed

lemma preliminary_diagonal_two_roots_exhaust_weight:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and roots: "2\<le>card(set_mset(proots(cut_poly 1 1 P)))"
 shows "v_degree 1 1 P=int(degree(cut_poly 1 1 P))"
proof -
 have one: "0<(1::nat)" by simp
 have rho: "0<(1::int)" by simp
 have sum: "0<(1::int)+1" by simp
 have divides: "(1::int) dvd int(1::nat)" by simp
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 obtain T where T: "T\<in>weyl_algebra" and Tnz: "T\<noteq>0"
   and Tweight: "ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 T)=int 1*(1+1)"
   and degree: "ramified_weight_deg 1 1 1
    (laurent_comp (polynomial_ramified_lift 1 P)(polynomial_ramified_lift 1 T)-
      laurent_comp (polynomial_ramified_lift 1 T)(polynomial_ramified_lift 1 P))=
    ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 P)"
   and face: "ramified_top_face_polynomial 1 1 1
    (laurent_comp (polynomial_ramified_lift 1 P)(polynomial_ramified_lift 1 T)-
      laurent_comp (polynomial_ramified_lift 1 T)(polynomial_ramified_lift 1 P))=
    ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 P)"
   using preliminary_companion_has_polynomial_cut_witness[OF source one pair direction rho divides]
     by blast
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have Ppos: "0<v_degree 1 1 P" by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Pnz: "P\<noteq>0" using Ppos by auto
 have LPnz: "polynomial_ramified_lift 1 P\<noteq>0"
   using polynomial_ramified_lift_injective[OF one P, where Q=0] Pnz
   by (auto simp: weyl_algebra_def)
 have LTnz: "polynomial_ramified_lift 1 T\<noteq>0"
   using polynomial_ramified_lift_injective[OF one T, where Q=0] Tnz
   by (auto simp: weyl_algebra_def)
 have budget: "card(set_mset(proots(ramified_top_face_polynomial 1 1 1
   (polynomial_ramified_lift 1 P))))\<le>degree(ramified_top_face_polynomial 1 1 1
   (-polynomial_ramified_lift 1 T))"
   by (rule ramified_source_companion_top_face_root_count[OF one rho sum
     polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier LPnz LTnz degree face Tweight])
 have negT: "-T\<in>weyl_algebra"
   using op_adjoin.diff[OF op_adjoin_zero T[unfolded weyl_algebra_def]]
     by (simp add: weyl_algebra_def)
 have negative_lift: "polynomial_ramified_lift 1 (-T)= -polynomial_ramified_lift 1 T"
   using polynomial_ramified_lift_diff[OF one, where P=0 and Q=T] T
   by (simp add: weyl_algebra_def)
 have negative_weight: "ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 (-T))=int(2::nat)"
   by (simp only: negative_lift ramifiedWeightDeg_neg[OF one polynomial_ramified_lift_carrier]
       Tweight; simp)
 have bound: "degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 (-T)))\<le>2"
   by (rule polynomialRamified_diagonal_topFace_natDegree_le[OF negT negative_weight])
 have actual_face:
   "ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 P)=cut_poly 1 1 P"
   by (rule polynomial_ramified_lift_top_face[OF one P rho divides])
 have actual_budget: "card(set_mset(proots(cut_poly 1 1 P)))\<le>
   degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 (-T)))"
   using budget by (simp only: actual_face negative_lift)

 have Ftwo: "degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 (-T)))=2"
   using roots actual_budget bound by arith
 have cut_nonzero: "cut_poly 1 1 P\<noteq>0" by (rule counterexample_diagonal_cut_ne_zero[OF pair])
 have roots_bound: "card(set_mset(proots(cut_poly 1 1 P)))\<le>degree(cut_poly 1 1 P)"
   using poly_roots_degree[OF cut_nonzero] by (simp only: set_count_proots[OF cut_nonzero])
 have Pdegree: "0<degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 P))"
   using roots roots_bound by (simp only: actual_face; arith)
 have Fdegree: "2\<le>degree(ramified_top_face_polynomial 1 1 1 (-polynomial_ramified_lift 1 T))"
   by (simp only: negative_lift[symmetric] Ftwo)
 have weight: "ramified_weight_deg 1 1 1 (polynomial_ramified_lift 1 P)=1*v_degree 1 1 P"
   by (simp only: polynomial_ramified_lift_weight_degree[OF one P]; simp)
 have identity: "v_degree 1 1 P*int(degree(ramified_top_face_polynomial 1 1 1 (-polynomial_ramified_lift 1 T)))=
   (int 1+ramified_cut_exponent 1 1 1)*int(degree(ramified_top_face_polynomial 1 1 1 (polynomial_ramified_lift 1 P)))"
   by (rule ramified_source_companion_endpoint_degree_identity[OF one rho divides sum
     polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier LPnz LTnz weight degree face Tweight Pdegree Fdegree])
 have negative_degree:
   "degree(ramified_top_face_polynomial 1 1 1 (-polynomial_ramified_lift 1 T))=2"
   using arg_cong[where f="\<lambda>S. degree(ramified_top_face_polynomial 1 1 1 S)", OF negative_lift[symmetric]]
   by (simp only: Ftwo)
 have exponent_value: "ramified_cut_exponent 1 1 1=1" by (simp add: ramified_cut_exponent_def)
 have scaled_identity: "v_degree 1 1 P*2=2*int(degree(cut_poly 1 1 P))"
   using identity
     by (simp only: negative_degree actual_face exponent_value of_nat_1 of_nat_numeral; simp)
 show ?thesis using scaled_identity by linarith
qed

lemma preliminary_diagonal_cut_factorization:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 shows "(\<exists>lam::complex. lam\<noteq>0 \<and> cut_poly 1 1 P=[:lam:]) \<or>
 (\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and>
 cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^k) \<or>
 (\<exists>lam alpha beta::complex. \<exists>u v::nat.
 lam\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>u \<and> 1\<le>v \<and>
 cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v)"
 by (rule complex_polynomial_two_root_factorization[OF counterexample_diagonal_cut_ne_zero[OF pair]
   preliminary_diagonal_cut_distinct_roots_le_two[OF source pair]])

lemma preliminary_two_root_cut_face:
 fixes P Q::"complex poly_operator" and lam alpha beta::complex and u v::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and lam: "lam\<noteq>0" and distinct: "alpha\<noteq>beta" and u: "1\<le>u" and v: "1\<le>v"
   and cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
 shows "leading_form 1 1 P=[:[:lam:]:]*
   (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
   (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
proof -
 let ?p="cut_poly 1 1 P"
 have nonzero: "?p\<noteq>0" by (rule counterexample_diagonal_cut_ne_zero[OF pair])
 have upos: "0<u" using u by arith
 have vpos: "0<v" using v by arith
 have alpha_zero: "poly ?p alpha=0"
   by (simp add: cut poly_mult poly_power zero_power[OF upos])
 have beta_zero: "poly ?p beta=0"
   by (simp add: cut poly_mult poly_power zero_power[OF vpos])
 have alpha: "alpha\<in>set_mset(proots ?p)" using alpha_zero nonzero by simp
 have beta: "beta\<in>set_mset(proots ?p)" using beta_zero nonzero by simp
 have subset: "{alpha,beta}\<subseteq>set_mset(proots ?p)" using alpha beta by blast
 have cardinal: "card {alpha,beta}\<le>card(set_mset(proots ?p))"
   by (rule card_mono) (simp, rule subset)
 have roots: "2\<le>card(set_mset(proots ?p))" using cardinal distinct by simp
 have weight: "v_degree 1 1 P=int(degree ?p)"
   by (rule preliminary_diagonal_two_roots_exhaust_weight[OF source pair roots])
 have degree: "degree ?p=u+v"
   by (simp add: cut degree_mult_eq degree_power_eq lam)
 have whole: "v_degree 1 1 P=int(0+u+v)" using weight by (simp only: degree; simp)
 show ?thesis using diagonal_face_eq_of_factored_cut[OF whole cut] by simp
qed

section \<open>Positive Cut Root Budget\<close>

lemma native_positive_companion_cut_degree_le_one:
 fixes T::"complex poly_operator" and sigma::nat
 assumes sigma: "1<sigma" and weight: "v_degree 1 (int sigma) T=1+int sigma"
 shows "degree(cut_poly 1 (int sigma) T)\<le>1"
proof (rule degree_le, intro allI impI)
 fix j::nat assume above: "1<j"
 have homogeneous: "weighted_homogeneous 1 (int sigma) (1+int sigma) (leading_form 1 (int sigma) T)"
   unfolding weight[symmetric] leading_form_def by (rule weighted_component_homogeneous)
 have zero: "biv_coeff (leading_form 1 (int sigma) T) i j=0" for i::nat
 proof (rule ccontr)
   assume nz: "\<not>biv_coeff (leading_form 1 (int sigma) T) i j=0"
   have member: "(i,j)\<in>biv_support(leading_form 1 (int sigma) T)"
     using nz by (simp add: biv_support_def)
   have all_weights:
     "\<forall>u\<in>biv_support(leading_form 1 (int sigma) T). pair_weight 1 (int sigma) u=1+int sigma"
     using homogeneous by (simp only: weighted_homogeneous_def)
   have point_weight: "pair_weight 1 (int sigma) (i,j)=1+int sigma"
     by (rule bspec[OF all_weights member])
   have eq: "int i+int sigma*int j=1+int sigma"
     using point_weight by (simp only: pair_weight_def fst_conv snd_conv mult_1_left mult.commute)
   have jp: "2\<le>int j" using above by simp
   have sp: "0<int sigma" using sigma by simp
   have lower: "2*int sigma\<le>int sigma*int j"
     using mult_left_mono[OF jp, of "int sigma"] sp by simp
   show False using eq lower sigma by linarith
 qed
 have rowzero: "coeff (leading_form 1 (int sigma) T) j=0"
   by (rule poly_eqI) (simp only: coeff_0 biv_coeff_def[symmetric] zero)
 show "coeff(cut_poly 1 (int sigma) T) j=0" by (simp add: cut_poly_coeff rowzero)
qed

lemma polynomialRamified_positive_companion_cut_natDegree_le_one:
 fixes T::"complex poly_operator" and sigma::nat
 assumes T: "T\<in>weyl_algebra" and sigma: "1<sigma"
 and weight: "ramified_weight_deg 1 1 (int sigma) (polynomial_ramified_lift 1 T)=1+int sigma"
 shows "degree(ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 T))\<le>1"
proof -
 have one: "0<(1::nat)" by simp
 have rho: "0<(1::int)" by simp
 have divides: "(1::int) dvd int(1::nat)" by simp
 have tw: "v_degree 1 (int sigma) T=1+int sigma"
   using weight by (simp only: polynomial_ramified_lift_weight_degree[OF one T]; simp)
 have face:
   "ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 T)=cut_poly 1 (int sigma) T"
   by (rule polynomial_ramified_lift_top_face[OF one T rho divides])
 show ?thesis by (simp only: face; rule native_positive_companion_cut_degree_le_one[OF sigma tw])
qed

lemma preliminary_positive_cut_distinct_roots_le_one:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput"
   and pair: "is_counterexample_pair P Q" and sigma: "1<sigma"
 shows "card(set_mset(proots(cut_poly 1 (int sigma) P)))\<le>1"
proof -
 have one: "0<(1::nat)" by simp
 have rho: "0<(1::int)" by simp
 have sum: "0<(1::int)+int sigma" using sigma by simp
 have divides: "(1::int) dvd int(1::nat)" by simp
 have direction: "is_direction 1 (int sigma)" using sigma by (simp add: is_direction_def)
 obtain T where T: "T\<in>weyl_algebra" and Tnz: "T\<noteq>0"
   and Tweight:
     "ramified_weight_deg 1 1 (int sigma) (polynomial_ramified_lift 1 T)=int 1*(1+int sigma)"
   and degree: "ramified_weight_deg 1 1 (int sigma)
    (laurent_comp (polynomial_ramified_lift 1 P)(polynomial_ramified_lift 1 T)-
      laurent_comp (polynomial_ramified_lift 1 T)(polynomial_ramified_lift 1 P))=
    ramified_weight_deg 1 1 (int sigma) (polynomial_ramified_lift 1 P)"
   and face: "ramified_top_face_polynomial 1 1 (int sigma)
    (laurent_comp (polynomial_ramified_lift 1 P)(polynomial_ramified_lift 1 T)-
      laurent_comp (polynomial_ramified_lift 1 T)(polynomial_ramified_lift 1 P))=
    ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 P)"
   using preliminary_companion_has_polynomial_cut_witness[OF source one pair direction rho divides]
     by blast
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have Ppos: "0<v_degree 1 (int sigma) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Pnz: "P\<noteq>0" using Ppos by auto
 have LPnz: "polynomial_ramified_lift 1 P\<noteq>0"
   using polynomial_ramified_lift_injective[OF one P, where Q=0] Pnz
   by (auto simp: weyl_algebra_def)
 have LTnz: "polynomial_ramified_lift 1 T\<noteq>0"
   using polynomial_ramified_lift_injective[OF one T, where Q=0] Tnz
   by (auto simp: weyl_algebra_def)
 have budget: "card(set_mset(proots(ramified_top_face_polynomial 1 1 (int sigma)
   (polynomial_ramified_lift 1 P))))\<le>degree(ramified_top_face_polynomial 1 1 (int sigma)
   (-polynomial_ramified_lift 1 T))"
   by (rule ramified_source_companion_top_face_root_count[OF one rho sum
     polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier LPnz LTnz degree face Tweight])
 have negT: "-T\<in>weyl_algebra"
   using op_adjoin.diff[OF op_adjoin_zero T[unfolded weyl_algebra_def]]
     by (simp add: weyl_algebra_def)
 have negative_lift: "polynomial_ramified_lift 1 (-T)= -polynomial_ramified_lift 1 T"
   using polynomial_ramified_lift_diff[OF one, where P=0 and Q=T] T
   by (simp add: weyl_algebra_def)
 have negative_weight:
   "ramified_weight_deg 1 1 (int sigma) (polynomial_ramified_lift 1 (-T))=1+int sigma"
   by (simp only: negative_lift ramifiedWeightDeg_neg[OF one polynomial_ramified_lift_carrier]
       Tweight; simp)
 have bound:
   "degree(ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 (-T)))\<le>1"
   by (rule polynomialRamified_positive_companion_cut_natDegree_le_one[OF negT sigma negative_weight])
 have actual_face:
   "ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 P)=cut_poly 1 (int sigma) P"
   by (rule polynomial_ramified_lift_top_face[OF one P rho divides])
 have actual_budget: "card(set_mset(proots(cut_poly 1 (int sigma) P)))\<le>
   degree(ramified_top_face_polynomial 1 1 (int sigma) (polynomial_ramified_lift 1 (-T)))"
   using budget by (simp only: actual_face negative_lift)
 show ?thesis by (rule order_trans[OF actual_budget bound])
qed

section \<open>GGV Horizontal Standard Cut\<close>

lemma subrectangular_horizontal_weight_and_cut_degree:
 fixes P::"complex poly_operator"
 assumes rectangle: "is_subrectangular_at P a b"
 shows "v_degree 1 0 P=int a \<and> degree(cut_poly 1 0 P)=b"
proof -
 have weight: "v_degree 1 0 P=int a" using subrectangular_v_degree[OF rectangle] by blast
 have corner: "(a,b)\<in>biv_support(leading_form 1 0 P)"
   by (rule subrectangular_corner_mem_horizontal[OF rectangle])
 have minimum: "pair_grade(a,b)\<le>pair_grade e"
   if member: "e\<in>biv_support(leading_form 1 0 P)" for e
 proof -
   have source: "e\<in>biv_support(pbw_symbol P)"
     using member by (auto simp: leading_form_def weighted_component_support)
   have homogeneous: "weighted_homogeneous 1 0 (v_degree 1 0 P) (leading_form 1 0 P)"
     unfolding leading_form_def by (rule weighted_component_homogeneous)
   have x: "fst e=a" using homogeneous member
     by (simp add: weighted_homogeneous_def pair_weight_def weight)
   have y: "snd e\<le>b" using rectangle source by (simp add: is_subrectangular_at_def)
   show ?thesis using y by (simp add: pair_grade_def x)
 qed
 show ?thesis using weight horizontal_cut_degree_of_min_grade_endpoint[OF corner minimum] by blast
qed

lemma preliminary_horizontal_maxRoot_above_corner:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rectangle: "is_subrectangular_at P a b" and orientation: "a<b"
   and face: "in_direction 1 0 P"
 shows "a<max_root_mult(cut_poly 1 0 P)"
proof -
 have weight: "v_degree 1 0 P=int a" and degree: "degree(cut_poly 1 0 P)=b"
   using subrectangular_horizontal_weight_and_cut_degree[OF rectangle] by blast+
 have positive: "0<degree(cut_poly 1 0 P)" using orientation by (simp only: degree; arith)
 have old: "((int 1 div 1)*v_degree 1 0 P)-
   (ramified_cut_exponent 1 1 0+int 1)*int(degree(cut_poly 1 0 P))<0"
   using orientation by (simp add: weight degree ramified_cut_exponent_def)
 have direction: "is_direction 1 0" by (simp add: is_direction_def)
 have negative: "((int 1 div 1)*v_degree 1 0 P)-
   (ramified_cut_exponent 1 1 0+int 1)*int(max_root_mult(cut_poly 1 0 P))<0"
   by (rule preliminary_companion_maxRoot_cut_grade_negative[OF source zero_less_one pair direction zero_less_one _ face positive old]) simp
 show ?thesis using negative by (simp add: weight ramified_cut_exponent_def)
qed

lemma preliminary_horizontal_cut_negative_old_face_exact_pair:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rectangle: "is_subrectangular_at P a b" and orientation: "a<b"
   and face: "in_direction 1 0 P"
 shows "\<exists>c. poly(cut_poly 1 0 P)c=0 \<and>
   rootMultiplicity c(cut_poly 1 0 P)=max_root_mult(cut_poly 1 0 P) \<and>
   (int a,max_root_mult(cut_poly 1 0 P))\<in>ramified_pbw_support 1
     (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)) \<and>
   (\<forall>u n. (u,n)\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)) \<longrightarrow>
     ramified_weight 1 1 0(u,n)=int a \<longrightarrow> max_root_mult(cut_poly 1 0 P)\<le>n \<and> u-int n<0) \<and>
   laurent_comp (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q))
     (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))-
   laurent_comp (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))
     (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q))=id"
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and bracket: "op_comp Q P-op_comp P Q=id"
   using pair by (auto simp: is_counterexample_pair_def)
 have weight: "v_degree 1 0 P=int a"
   using subrectangular_horizontal_weight_and_cut_degree[OF rectangle] by blast
 have beyond: "a<max_root_mult(cut_poly 1 0 P)"
   by (rule preliminary_horizontal_maxRoot_above_corner[OF source pair rectangle orientation face])
 obtain c where root: "poly(cut_poly 1 0 P)c=0" and maximum: "rootMultiplicity c(cut_poly 1 0 P)=max_root_mult(cut_poly 1 0 P)"
   using cutPoly_exists_maxRoot_of_InDir[OF zero_less_one face] by blast
 have corner: "(a,b)\<in>biv_support(leading_form 1 0 P)"
   by (rule subrectangular_corner_mem_horizontal[OF rectangle])
 have data: "(int a,max_root_mult(cut_poly 1 0 P))\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)) \<and>
   (\<forall>u n. (u,n)\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)) \<longrightarrow>
     ramified_weight 1 1 0(u,n)=int a \<longrightarrow> max_root_mult(cut_poly 1 0 P)\<le>n)"
   using polynomialRamifiedCut_root_start_on_old_face[OF zero_less_one P zero_less_one _ _ corner, where c=c]
   by (simp add: maximum weight ramified_cut_exponent_def)
 have negative: "max_root_mult(cut_poly 1 0 P)\<le>n \<and> u-int n<0"
   if support: "(u,n)\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))"
     and top: "ramified_weight 1 1 0(u,n)=int a" for u n
 proof -
   have lower: "max_root_mult(cut_poly 1 0 P)\<le>n" using data support top by blast
   have x: "u=int a" using top by (simp add: ramified_weight_def)
   show ?thesis using lower beyond by (simp only: x; arith)
 qed
 have exact: "laurent_comp (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q))
     (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))-
   laurent_comp (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))
     (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q))=id"
   by (rule ramified_cut_aut_exact_pair[OF zero_less_one polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier
     polynomial_ramified_lift_bracket_one[OF zero_less_one P Q bracket]])
 show ?thesis by (intro exI[of _ c]) (use root maximum data negative exact in blast)
qed

section \<open>GGV Linear Shear Minimality\<close>

lemma degreeMinimal_pair_of_same_total_degrees:
 fixes P Q R S::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and pair: "is_counterexample_pair R S"
   and R: "total_degree R=total_degree P" and S: "total_degree S=total_degree Q"
 shows "is_degree_minimal_counterexample_pair R S"
 using minimal pair unfolding is_degree_minimal_counterexample_pair_def
 by (simp only: R S; blast)

lemma polynomial_linear_cut_totalDeg_and_translate:
 fixes P Q R S::"complex poly_operator" and c::complex
 assumes pair: "is_counterexample_pair P Q" and recovered: "is_counterexample_pair R S"
   and recover:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 1 c (polynomial_ramified_lift 1 P)"
 shows "total_degree R=total_degree P \<and>
   cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:c,1:]"
proof -
 have P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
   using pair recovered by (simp_all add: is_counterexample_pair_def)
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 1 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Rpositive: "0<v_degree 1 1 R"
   by (rule counterexample_vDeg_pos_all_directions[OF recovered direction])
 have Pnz: "P\<noteq>0" using positive by auto
 have transport: "v_degree 1 1 R=v_degree 1 1 P \<and>
   cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:c,1:]"
   using polynomial_monomial_cut_weight_and_translate[OF P R Pnz,
     where sigma=1 and c=c] positive Rpositive recover by simp
 have equality: "int(total_degree R)=int(total_degree P)"
   using transport counterexample_diagonal_weight_eq_total_degree[OF pair]
     counterexample_diagonal_weight_eq_total_degree[OF recovered] by simp
 show ?thesis using equality transport by simp
qed

lemma degreeMinimal_linear_cut_recovers_pair:
 fixes P Q::"complex poly_operator" and c::complex
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<exists>R S. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:c,1:] \<and>
   cut_poly 1 1 S=pcompose (cut_poly 1 1 Q) [:c,1:] \<and>
   polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 1 c (polynomial_ramified_lift 1 P) \<and>
   polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 1 c (polynomial_ramified_lift 1 Q)"
proof -
 have pair: "is_counterexample_pair P Q"
   using minimal by (simp add: is_degree_minimal_counterexample_pair_def)
 obtain R S where RS: "is_counterexample_pair R S"
   and recoverR:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 1 c (polynomial_ramified_lift 1 P)"
   and recoverS:
     "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 1 c (polynomial_ramified_lift 1 Q)"
   using polynomial_monomial_cut_recovers_polynomial_counterexample[OF pair, where sigma=1 and c=c]
   by (simp; blast)
 have Rt: "total_degree R=total_degree P \<and>
   cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:c,1:]"
   by (rule polynomial_linear_cut_totalDeg_and_translate[OF pair RS recoverR])
 have St: "total_degree S=total_degree Q \<and>
   cut_poly 1 1 S=pcompose (cut_poly 1 1 Q) [:c,1:]"
   by (rule polynomial_linear_cut_totalDeg_and_translate[OF isCounterexamplePair_swap_neg[OF pair]
     isCounterexamplePair_swap_neg[OF RS] recoverS])
 have minRS: "is_degree_minimal_counterexample_pair R S"
   by (rule degreeMinimal_pair_of_same_total_degrees[OF minimal RS]) (use Rt St in blast)+
 show ?thesis by (intro exI[of _ R] exI[of _ S]) (use minRS Rt St recoverR recoverS in blast)
qed

lemma degreeMinimal_fourier_preserved:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "is_degree_minimal_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
proof -
 have pair: "is_counterexample_pair P Q"
   using minimal by (simp add: is_degree_minimal_counterexample_pair_def)
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pair by (simp_all add: is_counterexample_pair_def)
 show ?thesis by (rule degreeMinimal_pair_of_same_total_degrees[OF minimal
   isCounterexamplePair_fourier[OF pair] totalDeg_fourier_eq[OF P] totalDeg_fourier_eq[OF Q]])
qed

section \<open>Positive Binomial Reconstruction\<close>

lemma native_weighted_monomial_eq:
 "[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b=biv_monom lam a b"
 for lam::complex
proof -
 have scalar: "[:[:lam:]:]=monom (monom lam 0) 0" by (simp add: monom_0)
 show ?thesis by (simp only: scalar biv_monom_def monom_power mult_monom)
   (simp add: monom_0)
qed

lemma positive_face_eq_of_linear_power_cut:
 fixes P::"complex poly_operator" and lam alpha::complex and sigma a k::nat
 assumes degree: "v_degree 1 (int sigma) P=int(a+sigma*k)"
 and cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
 shows "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
proof -
 let ?X="biv_monom (1::complex) 1 0"
 let ?Y="biv_monom (1::complex) 0 1"
 let ?F="[:[:lam:]:]*?X^a*(?Y-[:[:alpha:]:]*?X^sigma)^k"
 have xhom: "weighted_homogeneous 1 (int sigma) 1 ?X"
   by (simp add: weighted_homogeneous_def weighted_support_monom pair_weight_def)
 have yhom: "weighted_homogeneous 1 (int sigma) (int sigma) ?Y"
   by (simp add: weighted_homogeneous_def weighted_support_monom pair_weight_def)
 have xshom: "weighted_homogeneous 1 (int sigma) (int sigma) (?X^sigma)"
   using cut_homogeneous_power[OF xhom, where k=sigma] by simp
 have binhom: "weighted_homogeneous 1 (int sigma) (int sigma) (?Y-[:[:alpha:]:]*?X^sigma)"
   by (rule cut_homogeneous_diff[OF yhom native_homogeneous_scalar_multiple[OF xshom]])
 have xa: "weighted_homogeneous 1 (int sigma) (int a) (?X^a)"
   using cut_homogeneous_power[OF xhom, where k=a] by simp
 have bk: "weighted_homogeneous 1 (int sigma) (int sigma*int k) ((?Y-[:[:alpha:]:]*?X^sigma)^k)"
   using cut_homogeneous_power[OF binhom, where k=k] by (simp add: mult.commute)
 have shaped: "weighted_homogeneous 1 (int sigma) (int(a+sigma*k)) ?F"
   using cut_homogeneous_mult[OF native_homogeneous_scalar_multiple[OF xa] bk] by simp
 have face_hom: "weighted_homogeneous 1 (int sigma) (int(a+sigma*k)) (leading_form 1 (int sigma) P)"
   unfolding degree[symmetric] leading_form_def by (rule weighted_component_homogeneous)
 have diff: "map_poly (\<lambda>p::complex poly. poly p 1)(A-B)=
   map_poly (\<lambda>p. poly p 1) A-map_poly (\<lambda>p. poly p 1) B" for A B
   by (rule poly_eqI) (simp add: coeff_map_poly poly_diff)
 have multiply: "map_poly (\<lambda>p::complex poly. poly p 1)(A*B)=
   map_poly (\<lambda>p. poly p 1) A*map_poly (\<lambda>p. poly p 1) B" for A B
   using cut_specialize_hom unfolding coefficient_hom_def by blast
 have special: "map_poly (\<lambda>p. poly p 1) ?F=[:lam:]*[:-alpha,1:]^k"
   by (simp only: multiply coefficient_hom_power[OF cut_specialize_hom] diff)
     (simp add: biv_monom_def map_poly_monom poly_monom map_poly_pCons monom_Suc monom_0
         one_pCons[symmetric])
 show ?thesis by (rule homogeneous_eq_of_specialization_eq[OF _ face_hom shaped])
   (simp, simp only: cut_poly_def[symmetric] special cut)
qed

lemma preliminary_positive_cut_factorization:
 fixes P Q::"complex poly_operator" and sigma::nat
 assumes source: "GGVPreliminaryCompanionInput"
   and pair: "is_counterexample_pair P Q" and sigma: "1<sigma"
 shows "(\<exists>lam::complex. lam\<noteq>0 \<and> cut_poly 1 (int sigma) P=[:lam:]) \<or>
   (\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and> cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k)"
proof -
 have direction: "is_direction 1 (int sigma)" using sigma by (simp add: is_direction_def)
 have positive: "0<v_degree 1 (int sigma) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have face_nonzero: "leading_form 1 (int sigma) P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF positive])
 have homogeneous:
   "weighted_homogeneous 1 (int sigma) (v_degree 1 (int sigma) P) (leading_form 1 (int sigma) P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have cutnz: "cut_poly 1 (int sigma) P\<noteq>0"
 proof
   assume zero: "cut_poly 1 (int sigma) P=0"
   have zerohom:
     "weighted_homogeneous 1 (int sigma) (v_degree 1 (int sigma) P) (0::complex bivariate)"
     by (simp add: weighted_homogeneous_def)
   have special:
     "map_poly (\<lambda>p. poly p 1) (leading_form 1 (int sigma) P)=map_poly (\<lambda>p. poly p 1) (0::complex bivariate)"
     using zero by (simp add: cut_poly_def)
   have "leading_form 1 (int sigma) P=0"
     by (rule homogeneous_eq_of_specialization_eq[OF zero_less_one homogeneous zerohom special])
   then show False using face_nonzero by contradiction
 qed
 show ?thesis
   by (rule complex_polynomial_one_root_factorization[OF cutnz preliminary_positive_cut_distinct_roots_le_one[OF source pair sigma]])
qed

lemma positive_cut_degree_axis_exponent:
 fixes P::"complex poly_operator" and sigma::nat
 assumes cutnz: "cut_poly 1 (int sigma) P\<noteq>0"
 shows "\<exists>a::nat. v_degree 1 (int sigma) P=int(a+sigma*degree(cut_poly 1 (int sigma) P))"
proof -
 let ?j="degree(cut_poly 1 (int sigma) P)"
 let ?F="leading_form 1 (int sigma) P"
 have top: "coeff(cut_poly 1 (int sigma) P) ?j\<noteq>0" using cutnz by simp
 have rownz: "coeff ?F ?j\<noteq>0" using top by (auto simp: cut_poly_coeff)
 obtain i::nat where coefficient: "coeff(coeff ?F ?j) i\<noteq>0"
   using rownz by (metis poly_eqI coeff_0)
 have member: "(i,?j)\<in>biv_support ?F" using coefficient by (simp add: biv_support_def biv_coeff_def)
 have weight: "pair_weight 1 (int sigma) (i,?j)=v_degree 1 (int sigma) P"
   using member by (simp add: leading_form_def weighted_component_support)
 have equation: "v_degree 1 (int sigma) P=int(i+sigma*degree(cut_poly 1 (int sigma) P))"
   using weight
     by (simp only: pair_weight_def fst_conv snd_conv mult_1_right of_nat_add of_nat_mult
         mult.commute; arith)
 show ?thesis by (rule exI[where x=i], rule equation)
qed

lemma preliminary_positive_face_binomial:
 fixes P Q::"complex poly_operator" and sigma::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1<sigma" and face: "in_direction 1 (int sigma) P"
 shows "\<exists>lam alpha::complex. \<exists>a k::nat. lam\<noteq>0 \<and> alpha\<noteq>0 \<and> 1\<le>k \<and>
   v_degree 1 (int sigma) P=int(a+sigma*k) \<and>
   leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
proof -
 have alternatives: "(\<exists>lam::complex. lam\<noteq>0 \<and> cut_poly 1 (int sigma) P=[:lam:]) \<or>
   (\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and> cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k)"
   by (rule preliminary_positive_cut_factorization[OF source pair sigma])
 from alternatives show ?thesis
 proof
   assume constant_case: "\<exists>lam::complex. lam\<noteq>0 \<and> cut_poly 1 (int sigma) P=[:lam:]"
   then obtain lam where lam: "lam\<noteq>0" and cut: "cut_poly 1 (int sigma) P=[:lam:]" by blast
   have cutnz: "cut_poly 1 (int sigma) P\<noteq>0" using lam by (simp add: cut)
   have exponent_exists: "\<exists>a::nat. v_degree 1 (int sigma) P=int a"
     using positive_cut_degree_axis_exponent[where P=P and sigma=sigma, OF cutnz] by (simp add: cut)
   obtain a::nat where degree: "v_degree 1 (int sigma) P=int a"
     using exponent_exists by blast
   have shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a"
     using positive_face_eq_of_linear_power_cut[where P=P and lam=lam and alpha=0 and sigma=sigma and a=a and k=0] degree cut
       by simp
   have support: "card(biv_support(leading_form 1 (int sigma) P))\<le>1"
     using native_weighted_monomial_eq[where lam=lam and a=a and b=0] lam
     by (simp add: shape weighted_support_monom)
   show ?thesis using face support by (simp add: in_direction_def)
 next
   assume power_case: "\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and> cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
   then obtain lam alpha k where lam: "lam\<noteq>0" and k: "1\<le>k"
     and cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k" by blast
   have cutnz: "cut_poly 1 (int sigma) P\<noteq>0" using lam by (simp add: cut)
   have exponent_exists: "\<exists>a::nat. v_degree 1 (int sigma) P=int(a+sigma*k)"
     using positive_cut_degree_axis_exponent[where P=P and sigma=sigma, OF cutnz]
     by (simp add: cut degree_mult_eq degree_power_eq lam)
   obtain a::nat where degree: "v_degree 1 (int sigma) P=int(a+sigma*k)"
     using exponent_exists by blast
   have shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
     by (rule positive_face_eq_of_linear_power_cut[OF degree cut])
   have alpha: "alpha\<noteq>0"
   proof
     assume az: "alpha=0"
     have reduced:
       "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
       using shape by (simp add: az)
     have monomial: "leading_form 1 (int sigma) P=biv_monom lam a k"
       by (rule trans[OF reduced native_weighted_monomial_eq])
     have support: "card(biv_support(leading_form 1 (int sigma) P))\<le>1"
       by (simp add: monomial weighted_support_monom lam)
     show False using face support by (simp add: in_direction_def)
   qed
   show ?thesis using lam alpha k degree shape by blast
 qed
qed

section \<open>GGV Minimal Diagonal Degree\<close>

lemma degreeMinimal_full_degree_diagonal_cut_pair:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<exists>R S. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   degree(cut_poly 1 1 R)=total_degree R"
proof -
 have pair: "is_counterexample_pair P Q"
   using minimal by (simp add: is_degree_minimal_counterexample_pair_def)
 have nonzero: "cut_poly 1 1 P\<noteq>0" by (rule counterexample_diagonal_cut_ne_zero[OF pair])
 have evaluation: "\<exists>c. poly (cut_poly 1 1 P) c\<noteq>0"
   using nonzero poly_all_0_iff_0[where p="cut_poly 1 1 P"] by blast
 obtain c where c: "poly (cut_poly 1 1 P) c\<noteq>0" using evaluation by blast
 obtain A B where minAB: "is_degree_minimal_counterexample_pair A B"
   and degreeA: "total_degree A=total_degree P" and degreeB: "total_degree B=total_degree Q"
   and translate: "cut_poly 1 1 A=pcompose (cut_poly 1 1 P) [:c,1:]"
   using degreeMinimal_linear_cut_recovers_pair[OF minimal, where c=c] by blast
 have pairAB: "is_counterexample_pair A B"
   using minAB by (simp add: is_degree_minimal_counterexample_pair_def)
 have A: "A\<in>weyl_algebra" and B: "B\<in>weyl_algebra"
   using pairAB by (simp_all add: is_counterexample_pair_def)
 have constant_coefficient: "coeff(cut_poly 1 1 A) 0\<noteq>0"
   using c by (simp add: translate coeff_pcompose_0)
 have weightA: "v_degree 1 1 A=int(total_degree A)"
   by (rule counterexample_diagonal_weight_eq_total_degree[OF pairAB])
 have axis: "(total_degree A,0)\<in>biv_support(leading_form 1 1 A)"
 proof -
   have weight: "pair_weight 1 1 (total_degree A,0)=v_degree 1 1 A"
     by (simp add: pair_weight_def weightA)
   have coefficient: "biv_coeff (leading_form 1 1 A) (total_degree A) 0\<noteq>0"
     using constant_coefficient
       by (simp only: cutPoly_coeff_at_face_point[OF zero_less_one weight]; simp)
   show ?thesis using coefficient by (simp add: biv_support_def)
 qed
 let ?R="fourier_alg_hom A"
 let ?S="fourier_alg_hom B"
 have minRS: "is_degree_minimal_counterexample_pair ?R ?S"
   by (rule degreeMinimal_fourier_preserved[OF minAB])
 have pairRS: "is_counterexample_pair ?R ?S" by (rule isCounterexamplePair_fourier[OF pairAB])
 have point: "(0,total_degree ?R)\<in>biv_support(leading_form 1 1 ?R)"
   using fourier_diagonal_point_mem[OF A axis] by (simp add: totalDeg_fourier_eq[OF A])
 have weightR: "v_degree 1 1 ?R=int(total_degree ?R)"
   by (rule counterexample_diagonal_weight_eq_total_degree[OF pairRS])
 have weight: "pair_weight 1 1 (0,total_degree ?R)=v_degree 1 1 ?R"
   by (simp add: pair_weight_def weightR)
 have coefficient: "coeff(cut_poly 1 1 ?R)(total_degree ?R)\<noteq>0"
   using point by (simp only: cutPoly_coeff_at_face_point[OF zero_less_one weight])
     (simp add: biv_support_def)
 have full: "degree(cut_poly 1 1 ?R)=total_degree ?R"
   by (rule antisym[OF diagonal_cut_natDegree_le[OF weightR] le_degree[OF coefficient]])
 show ?thesis by (intro exI[of _ ?R] exI[of _ ?S])
   (use minRS degreeA degreeB full
       in \<open>simp add: totalDeg_fourier_eq[OF A] totalDeg_fourier_eq[OF B]\<close>)
qed

section \<open>GGV Singleton Diagonal Mate\<close>

lemma counterexample_singleton_diagonal_mate:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes pair: "is_counterexample_pair P Q"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)"
   and a: "0<a" and b: "0<b"
 shows "\<exists>c d::nat. 0<c \<and> 0<d \<and> total_degree Q=c+d \<and>
   (c,d)\<in>biv_support(leading_form 1 1 Q) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 1 Q). e=(c,d)) \<and> a*d=b*c"
proof -
 let ?R="leading_form 1 1 P"
 let ?S="leading_form 1 1 Q"
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have Ppos: "0<v_degree 1 1 P" by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Qpos: "0<v_degree 1 1 Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have Rnz: "?R\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Ppos])
 have Snz: "?S\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Qpos])
 have Rhom: "pair_weight 1 1 e=v_degree 1 1 P" if "e\<in>biv_support ?R" for e
   using that by (simp add: leading_form_def weighted_component_support)
 have Shom: "pair_weight 1 1 e=v_degree 1 1 Q" if "e\<in>biv_support ?S" for e
   using that by (simp add: leading_form_def weighted_component_support)
 have bracket: "biv_poisson ?S ?R=0"
   by (rule counterexample_leadingPoisson_zero_all_directions[OF pair direction])
 have weight_nonzero: "(1::int)\<noteq>0 \<or> (1::int)\<noteq>0" by simp
 obtain u v r t where u: "u\<in>biv_support ?S" and v: "v\<in>biv_support ?S"
   and r: "r\<in>biv_support ?R" and t: "t\<in>biv_support ?R"
   and maximum: "\<forall>e\<in>biv_support ?S. pair_weight 1 (-1) e\<le>pair_weight 1 (-1) u"
   and minimum: "\<forall>e\<in>biv_support ?S. pair_weight 1 (-1) v\<le>pair_weight 1 (-1) e"
   and detu: "(of_nat(snd u)::complex)* of_nat(fst r)- of_nat(fst u)* of_nat(snd r)=0"
   and detv: "(of_nat(snd v)::complex)* of_nat(fst t)- of_nat(fst v)* of_nat(snd t)=0"
   using poisson_homogeneous_support_endpoints_collinear[OF weight_nonzero Shom Rhom Snz Rnz bracket]
     by blast
 have rpair: "r=(a,b)" by (rule unique[OF r])
 have tpair: "t=(a,b)" by (rule unique[OF t])
 have castu: "(of_nat (a*snd u)::complex)= of_nat(b*fst u)"
   using detu by (simp add: rpair mult.commute)
 have castv: "(of_nat (a*snd v)::complex)= of_nat(b*fst v)"
   using detv by (simp add: tpair mult.commute)
 have prop_u: "a*snd u=b*fst u" using castu by (simp only: of_nat_eq_iff)
 have prop_v: "a*snd v=b*fst v" using castv by (simp only: of_nat_eq_iff)
 have cast_zu: "int(a*snd u)=int(b*fst u)"
   by (rule arg_cong[where f=int, OF prop_u])
 have cast_zv: "int(a*snd v)=int(b*fst v)"
   by (rule arg_cong[where f=int, OF prop_v])
 have zu: "int a*int(snd u)=int b*int(fst u)"
   using cast_zu by (simp only: of_nat_mult)
 have zv: "int a*int(snd v)=int b*int(fst v)"
   using cast_zv by (simp only: of_nat_mult)
 have sumu: "int(fst u)+int(snd u)=v_degree 1 1 Q"
   using Shom[OF u] by (simp add: pair_weight_def)
 have sumv: "int(fst v)+int(snd v)=v_degree 1 1 Q"
   using Shom[OF v] by (simp add: pair_weight_def)
 have difference: "int(fst u)-int(fst v)=int(snd v)-int(snd u)" using sumu sumv by arith
 have cancel: "(int a+int b)*(int(fst u)-int(fst v))=0"
 proof -
   have "(int a+int b)*(int(fst u)-int(fst v))=
     int a*(int(snd v)-int(snd u))+int b*(int(fst u)-int(fst v))"
     by (simp only: distrib_right difference)
   also have "...=0" by (simp only: right_diff_distrib zu zv; arith)
   finally show ?thesis .
 qed
 have sum_nonzero: "int a+int b\<noteq>0" using a by simp
 have xeq: "fst u=fst v" using cancel by (simp add: sum_nonzero)
 have yeq: "snd u=snd v" using sumu sumv xeq by simp
 have uv: "u=v" by (rule prod_eqI[OF xeq yeq])
 have singleton: "e=u" if e: "e\<in>biv_support ?S" for e
 proof (rule exponent_eq_of_weights_eq_of_perp_eq[OF weight_nonzero])
   show "pair_weight 1 1 e=pair_weight 1 1 u" by (simp only: Shom[OF e] Shom[OF u])
   show "pair_weight 1 (-1) e=pair_weight 1 (-1) u"
     using maximum minimum e uv by (intro antisym) blast+
 qed
 have positive_sum: "0<fst u+snd u"
 proof (rule ccontr)
   assume nonpositive: "\<not>0<fst u+snd u"
   have xzero: "fst u=0" and yzero: "snd u=0" using nonpositive by arith+
   have zero_degree: "v_degree 1 1 Q=0" using sumu by (simp add: xzero yzero)
   show False using Qpos zero_degree by arith
 qed
 have xpos: "0<fst u"
 proof (rule ccontr)
   assume "\<not>0<fst u" then have zero: "fst u=0" by arith
   have "snd u=0" using prop_u a zero by simp
   then show False using positive_sum zero by simp
 qed
 have ypos: "0<snd u"
 proof (rule ccontr)
   assume "\<not>0<snd u" then have zero: "snd u=0" by arith
   have "fst u=0" using prop_u b zero by simp
   then show False using positive_sum zero by simp
 qed
 have degree: "total_degree Q=fst u+snd u"
   using sumu
     counterexample_diagonal_weight_eq_total_degree[OF isCounterexamplePair_swap_neg[OF pair]]
     by simp
 have point: "(fst u,snd u)\<in>biv_support ?S" using u by (simp only: prod.collapse)
 have only: "\<forall>e\<in>biv_support ?S. e=(fst u,snd u)"
 proof (intro ballI)
   fix e assume member: "e\<in>biv_support ?S"
   have "e=u" by (rule singleton[OF member])
   then show "e=(fst u,snd u)" by (simp only: prod.collapse)
 qed
 show ?thesis
 proof (rule exI[of _ "fst u"], rule exI[of _ "snd u"], intro conjI)
   show "0<fst u" by (rule xpos)
   show "0<snd u" by (rule ypos)
   show "total_degree Q=fst u+snd u" by (rule degree)
   show "(fst u,snd u)\<in>biv_support ?S" by (rule point)
   show "\<forall>e\<in>biv_support ?S. e=(fst u,snd u)" by (rule only)
   show "a*snd u=b*fst u" by (rule prop_u)
 qed
qed

lemma preliminary_companion_singleton_diagonal_pair_subrectangular:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and diagonal: "total_degree P=a+b" and occupied: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)"
   and a: "0<a" and b: "0<b"
 shows "\<exists>c d::nat. 0<c \<and> 0<d \<and>
   is_subrectangular_at P a b \<and> is_subrectangular_at Q c d \<and> a*d=b*c"
proof -
 obtain c d where c: "0<c" and d: "0<d" and degree: "total_degree Q=c+d"
   and point: "(c,d)\<in>biv_support(leading_form 1 1 Q)"
   and only: "\<forall>e\<in>biv_support(leading_form 1 1 Q). e=(c,d)"
   and proportional: "a*d=b*c"
   using counterexample_singleton_diagonal_mate[OF pair unique a b] by blast
 have rectangleP: "is_subrectangular_at P a b"
   by (rule preliminary_companion_singleton_diagonal_subrectangular[OF source pair diagonal occupied unique a b])
 have rectangleQ: "is_subrectangular_at Q c d"
   by (rule preliminary_companion_singleton_diagonal_subrectangular[OF source
     isCounterexamplePair_swap_neg[OF pair] degree point _ c d]) (use only in blast)
 show ?thesis
   by (intro exI[of _ c] exI[of _ d]) (use c d rectangleP rectangleQ proportional in blast)
qed

section \<open>Positive Shear Monomial Face\<close>

lemma polynomial_root_shear_monomial_face:
 fixes P Q::"complex poly_operator" and sigma a k::nat and lam alpha::complex
 assumes pair: "is_counterexample_pair P Q"
 and degree: "v_degree 1 (int sigma) P=int(a+sigma*k)"
 and cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
 shows "\<exists>R S::complex poly_operator. is_counterexample_pair R S \<and>
   polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P) \<and>
   leading_form 1 (int sigma) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
proof -
 obtain R S where RS: "is_counterexample_pair R S"
 and recover:
   "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P)"
 and weight: "v_degree 1 (int sigma) R=v_degree 1 (int sigma) P"
 and newcut: "cut_poly 1 (int sigma) R=[:lam:]*[:0,1:]^k"
   using polynomial_monomial_cut_removes_root[OF pair cut] by blast
 have degreeR: "v_degree 1 (int sigma) R=int(a+sigma*k)" using weight degree by simp
 have shape: "leading_form 1 (int sigma) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
   using positive_face_eq_of_linear_power_cut[where P=R and lam=lam and alpha=0 and sigma=sigma and a=a and k=k,
     OF degreeR] newcut by simp
 show ?thesis by (intro exI[of _ R] exI[of _ S]) (use RS recover shape in blast)
qed

lemma preliminary_positive_face_shear_monomial:
 fixes P Q::"complex poly_operator" and sigma::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1<sigma" and face: "in_direction 1 (int sigma) P"
 shows "\<exists>lam alpha::complex. \<exists>a k::nat. \<exists>R S::complex poly_operator.
   lam\<noteq>0 \<and> alpha\<noteq>0 \<and> 1\<le>k \<and> is_counterexample_pair R S \<and>
   polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P) \<and>
   leading_form 1 (int sigma) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
proof -
 obtain lam alpha a k where lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0" and k: "1\<le>k"
 and degree: "v_degree 1 (int sigma) P=int(a+sigma*k)"
 and shape:
   "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
   using preliminary_positive_face_binomial[OF source pair sigma face] by blast
 have cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
   by (rule positive_binomial_face_cut[OF shape])
 obtain R S where RS: "is_counterexample_pair R S"
 and recover:
   "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P)"
 and mono: "leading_form 1 (int sigma) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
   using polynomial_root_shear_monomial_face[OF pair degree cut] by blast
 show ?thesis using lam alpha k RS recover mono by blast
qed

section \<open>Positive Descent Invariant\<close>

lemma preliminary_positive_binomial_at_top_point:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1<sigma" and face: "in_direction 1 (int sigma) P"
 and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
 and upper: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d\<le>b"
 shows "\<exists>lam alpha::complex. lam\<noteq>0 \<and> alpha\<noteq>0 \<and>
   v_degree 1 (int sigma) P=int(a+sigma*b) \<and>
   leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^b"
proof -
 obtain lam alpha a' k where lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0" and kp: "1\<le>k"
 and degree: "v_degree 1 (int sigma) P=int(a'+sigma*k)"
 and shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a'*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
   using preliminary_positive_face_binomial[OF source pair sigma face] by blast
 have data: "(a',k)\<in>biv_support(leading_form 1 (int sigma) P) \<and>
   (\<forall>d\<in>biv_support(leading_form 1 (int sigma) P). snd d\<le>k)"
   by (rule positive_binomial_top_face_point[OF lam degree shape])
 have bk: "b\<le>k" using data member by auto
 have raw: "(a',k)\<in>biv_support(pbw_symbol P)"
   using data by (auto simp: leading_form_def weighted_component_support)
 have kb: "k\<le>b" using upper[OF raw] by simp
 have keq: "k=b" using bk kb by arith
 have pointweight: "pair_weight 1 (int sigma) (a,b)=v_degree 1 (int sigma) P"
   using member by (simp add: leading_form_def weighted_component_support)
 have aeq: "a'=a" using pointweight degree keq by (simp add: pair_weight_def)
 show ?thesis using lam alpha degree shape keq aeq by blast
qed

section \<open>Positive Shear Finite Descent\<close>

lemma weighted_monomial_support:
 fixes lam::complex and a b::nat
 assumes lam: "lam\<noteq>0"
 shows "biv_support([:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b)={(a,b)}"
 by (simp only: native_weighted_monomial_eq weighted_support_monom[OF lam])

lemma preliminary_positive_descent_shear_step:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1\<le>sigma" and bp: "0<b"
 and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> d=(a,b)"
 and bad: "\<exists>d\<in>biv_support(pbw_symbol P). a+b<fst d+snd d"
 shows "\<exists>tau::nat. \<exists>R S::complex poly_operator. 1<tau \<and> tau<sigma \<and>
   is_counterexample_pair R S \<and> biv_support(leading_form 1 (int tau) R)={(a,b)}"
proof -
 have upper: "\<forall>d\<in>biv_support(pbw_symbol P). snd d\<le>b"
   by (rule preliminary_positive_last_point_y_bound[OF source pair sigma member _ bp])
      (use unique in auto)
 obtain tau where tau: "1<tau" and small: "tau<sigma"
 and face: "in_direction 1 (int tau) P" and point: "(a,b)\<in>biv_support(leading_form 1 (int tau) P)"
   using preliminary_positive_singleton_next_integer_face[OF source pair sigma bp member unique bad]
     by blast
 obtain lam alpha where lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
 and degree: "v_degree 1 (int tau) P=int(a+tau*b)"
 and shape: "leading_form 1 (int tau) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^tau)^b"
   using preliminary_positive_binomial_at_top_point[OF source pair tau face point] upper by blast
 have cut: "cut_poly 1 (int tau) P=[:lam:]*[:-alpha,1:]^b"
   by (rule positive_binomial_face_cut[OF shape])
 obtain R S where RS: "is_counterexample_pair R S"
 and mono: "leading_form 1 (int tau) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b"
   using polynomial_root_shear_monomial_face[OF pair degree cut] by blast
 have support: "biv_support(leading_form 1 (int tau) R)={(a,b)}"
   by (simp only: mono weighted_monomial_support[OF lam])
 show ?thesis using tau small RS support by blast
qed

lemma totalDeg_eq_of_support_sum_bound:
 fixes P::"complex poly_operator" and a b::nat
 assumes point: "(a,b)\<in>biv_support(pbw_symbol P)"
 and upper: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d+snd d\<le>a+b"
 shows "total_degree P=a+b"
proof -
 have lo: "a+b\<le>total_degree P" using support_total_degree_bound[OF point] by simp
 have hi: "total_degree P\<le>a+b"
   unfolding total_degree_def by (rule Max.boundedI) (use upper in auto)
 show ?thesis using lo hi by arith
qed

lemma preliminary_positive_singleton_finite_descent:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1\<le>sigma" and bp: "0<b"
 and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> d=(a,b)"
 shows "\<exists>R S::complex poly_operator. is_counterexample_pair R S \<and> total_degree R=a+b"
using pair sigma member unique
proof (induction sigma arbitrary: P Q rule: less_induct)
 case (less sigma)
 show ?case
 proof (cases "\<exists>d\<in>biv_support(pbw_symbol P). a+b<fst d+snd d")
   case True
   obtain tau R S where tau: "1<tau" and small: "tau<sigma" and RS: "is_counterexample_pair R S"
   and support: "biv_support(leading_form 1 (int tau) R)={(a,b)}"
     using preliminary_positive_descent_shear_step[OF source less.prems(1,2) bp less.prems(3,4) True]
       by blast
   have point: "(a,b)\<in>biv_support(leading_form 1 (int tau) R)" by (simp add: support)
   have only: "d=(a,b)" if "d\<in>biv_support(leading_form 1 (int tau) R)" for d
     using that by (simp add: support)
   show ?thesis by (rule less.IH[OF small RS _ point only]) (use tau in arith)
 next
   case False
   have raw: "(a,b)\<in>biv_support(pbw_symbol P)"
     using less.prems(3) by (simp add: leading_form_def weighted_component_support)
   have upper: "fst d+snd d\<le>a+b" if "d\<in>biv_support(pbw_symbol P)" for d
     using False that by auto
   have degree: "total_degree P=a+b" by (rule totalDeg_eq_of_support_sum_bound[OF raw upper])
   show ?thesis using less.prems(1) degree by blast
 qed
qed

end
