theory GGV_Minimal_Crossing
  imports Positive_Shear_Descent Negative_Face_Adjacency Polynomial_Cut_Recovery
    Ordered_Crossing_Ratios Fourier_Weyl_Automorphism Positive_Diagonal_Map
    Weyl_Symbol_Contractions Positive_Fourier_Rectangle Horizontal_Companion_Reduction
    Companion_Endpoint_Geometry
begin

hide_const (open) Fourier_Weyl_Automorphism.Q

text \<open>GGV horizontal/single-factor/two-root standardization, proportional/positive/pure-
linear minimal exclusions, minimal crossing pairs, and small-crossing assembly.\<close>

section \<open>GGV Single Factor Standardization\<close>

lemma degreeMinimal_single_factor_subrectangular_pair:
 fixes P Q::"complex poly_operator" and lam alpha::complex and a k::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and lam: "lam\<noteq>0" and a: "0<a" and k: "0<k"
   and diagonal: "total_degree P=a+k"
   and cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^k"
 shows "\<exists>R S u v. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   0<u \<and> 0<v \<and> is_subrectangular_at R a k \<and> is_subrectangular_at S u v \<and> a*v=k*u"
proof -
 obtain R S where minRS: "is_degree_minimal_counterexample_pair R S"
   and degreeR: "total_degree R=total_degree P" and degreeS: "total_degree S=total_degree Q"
   and translate: "cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:alpha,1:]"
   using degreeMinimal_linear_cut_recovers_pair[OF minimal, where c=alpha] by blast
 have pairRS: "is_counterexample_pair R S"
   using minRS by (simp add: is_degree_minimal_counterexample_pair_def)
 have affine: "pcompose ([:-alpha,1:]::complex poly) [:alpha,1:]=[:0,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have shifted: "cut_poly 1 1 R=[:lam:]*[:0,1:]^k"
   using translate by (simp add: cut pcompose_smult native_pcompose_power affine)
 have weight: "v_degree 1 1 R=int(a+k+0)"
   using counterexample_diagonal_weight_eq_total_degree[OF pairRS] degreeR diagonal by simp
 have shape: "leading_form 1 1 R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
   using diagonal_face_eq_of_factored_cut[where P=R and lam=lam and alpha=0 and beta=0 and a=a and u=k and v=0, OF weight]
     shifted by simp
 have support: "biv_support(leading_form 1 1 R)={(a,k)}"
   by (simp only: shape weighted_monomial_support[OF lam])
 have member: "(a,k)\<in>biv_support(leading_form 1 1 R)" by (simp only: support; simp)
 have unique: "e=(a,k)" if "e\<in>biv_support(leading_form 1 1 R)" for e
   using that by (simp only: support; simp)
 have total: "total_degree R=a+k" by (simp only: degreeR diagonal)
 obtain u v where u: "0<u" and v: "0<v"
   and rectangleR: "is_subrectangular_at R a k" and rectangleS: "is_subrectangular_at S u v"
   and proportional: "a*v=k*u"
   using preliminary_companion_singleton_diagonal_pair_subrectangular[OF
     preliminary_companion_from_actual_GGV_companion pairRS total member unique a k] by blast
 show ?thesis by (intro exI[of _ R] exI[of _ S] exI[of _ u] exI[of _ v])
   (use minRS degreeR degreeS u v rectangleR rectangleS proportional in blast)
qed

section \<open>Polynomial Horizontal Cut Rectangle\<close>

lemma polynomial_horizontal_cut_preserves_subrectangular:
 fixes P R::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
   and rectangle: "is_subrectangular_at P a b"
   and recover:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)"
 shows "is_subrectangular_at R a b"
proof -
 have point: "(a,b)\<in>biv_support(pbw_symbol P)" and ybound:
   "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd e\<le>b"
   using rectangle by (auto simp: is_subrectangular_at_def)
 have pointR: "(a,b)\<in>biv_support(pbw_symbol R)"
   by (rule polynomial_cut_preserves_top_row_point[OF P R ybound point recover])
 have yR: "\<forall>e\<in>biv_support(pbw_symbol R). snd e\<le>b"
   using polynomial_cut_preserves_y_bound_and_top_row[OF P R ybound recover] by blast
 have weight: "v_degree 1 0 P=int a" using subrectangular_v_degree[OF rectangle] by blast
 have oldupper: "ramified_weight 1 1 0(u,n)\<le>int a"
   if support: "(u,n)\<in>ramified_pbw_support 1(polynomial_ramified_lift 1 P)" for u n
   using polynomialRamifiedLift_weight_le_scaled_vDeg[OF zero_less_one P, where rho=1 and sigma=0 and u=u and n=n] support
   by (simp add: weight)
 have xR: "fst e\<le>a" if member: "e\<in>biv_support(pbw_symbol R)" for e
 proof -
   have lifted: "(int(fst e),snd e)\<in>ramified_pbw_support 1(polynomial_ramified_lift 1 R)"
     using polynomialRamifiedLift_support_iff_symbol[OF zero_less_one R, where k="int(fst e)" and j="snd e"] member
     by (auto simp: prod.collapse)
   have cutmember:
     "(int(fst e),snd e)\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))"
     using lifted by (simp only: recover)
   have upper: "ramified_weight 1 1 0(int(fst e),snd e)\<le>1*int a"
     by (rule ramified_cut_aut_weight_upper[where r="int a", OF zero_less_one polynomial_ramified_lift_carrier _ _ _ _ cutmember])
       (use oldupper in auto)
   show ?thesis using upper by (simp add: ramified_weight_def)
 qed
 show ?thesis using pointR yR xR by (auto simp: is_subrectangular_at_def)
qed

lemma subrectangular_totalDeg_eq:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and rectangle: "is_subrectangular_at P a b"
 shows "total_degree P=a+b"
proof -
 have rectangle_data: "(a,b)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a \<and> snd e\<le>b)"
   using rectangle by (simp only: is_subrectangular_at_def; blast)
 have point: "(a,b)\<in>biv_support(pbw_symbol P)" by (rule conjunct1[OF rectangle_data])
 have bound: "fst e+snd e\<le>a+b" if member: "e\<in>biv_support(pbw_symbol P)" for e
 proof -
   have coordinates: "fst e\<le>a \<and> snd e\<le>b"
     by (rule bspec[OF conjunct2[OF rectangle_data] member])
   show ?thesis using coordinates by arith
 qed
 show ?thesis by (rule totalDeg_eq_of_support_sum_bound[OF point bound])
qed

lemma polynomial_horizontal_cut_preserves_totalDeg:
 fixes P R::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
   and rectangle: "is_subrectangular_at P a b"
   and recover:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)"
 shows "total_degree R=total_degree P"
 by (simp only: subrectangular_totalDeg_eq[OF R polynomial_horizontal_cut_preserves_subrectangular[OF P R rectangle recover]]
   subrectangular_totalDeg_eq[OF P rectangle])

section \<open>GGV Horizontal Minimality\<close>

lemma degreeMinimal_horizontal_cut_preserved:
 fixes P Q R S::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and rectangleP: "is_subrectangular_at P a b" and rectangleQ: "is_subrectangular_at Q u v"
   and pairRS: "is_counterexample_pair R S"
   and recoverR:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)"
   and recoverS:
     "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q)"
 shows "is_degree_minimal_counterexample_pair R S"
proof -
 have pairPQ: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pairPQ by (auto simp: is_counterexample_pair_def)
 have R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using pairRS by (auto simp: is_counterexample_pair_def)
 have Rd: "total_degree R=total_degree P"
   by (rule polynomial_horizontal_cut_preserves_totalDeg[OF P R rectangleP recoverR])
 have Sd: "total_degree S=total_degree Q"
   by (rule polynomial_horizontal_cut_preserves_totalDeg[OF Q S rectangleQ recoverS])
 show ?thesis by (rule degreeMinimal_pair_of_same_total_degrees[OF minimal pairRS Rd Sd])
qed

lemma degreeMinimal_horizontal_cut_recovers_pair:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and rectangleP: "is_subrectangular_at P a b" and rectangleQ: "is_subrectangular_at Q u v"
 shows "\<exists>R S. is_degree_minimal_counterexample_pair R S \<and> is_subrectangular_at R a b \<and> is_subrectangular_at S u v \<and>
   polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P) \<and>
   polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q)"
proof -
 have pairPQ: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 obtain R S where pairRS: "is_counterexample_pair R S"
   and recoverR:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)"
   and recoverS:
     "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 Q)"
   using horizontal_cut_recovers_polynomial_counterexample[OF pairPQ, where c=c] by blast
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pairPQ by (auto simp: is_counterexample_pair_def)
 have R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using pairRS by (auto simp: is_counterexample_pair_def)
 show ?thesis by (rule exI[of _ R], rule exI[of _ S])
   (use degreeMinimal_horizontal_cut_preserved[OF minimal rectangleP rectangleQ pairRS recoverR recoverS]
     polynomial_horizontal_cut_preserves_subrectangular[OF P R rectangleP recoverR]
     polynomial_horizontal_cut_preserves_subrectangular[OF Q S rectangleQ recoverS] recoverR recoverS in blast)
qed

lemma preliminary_degreeMinimal_horizontal_standardization:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput"
   and minimal: "is_degree_minimal_counterexample_pair P Q"
   and rectangleP: "is_subrectangular_at P a b" and rectangleQ: "is_subrectangular_at Q u v"
   and orientation: "a<b" and face: "in_direction 1 0 P"
 shows "\<exists>R S. is_degree_minimal_counterexample_pair R S \<and> is_subrectangular_at R a b \<and> is_subrectangular_at S u v \<and>
   (\<forall>e\<in>biv_support(leading_form 1 0 R). pair_grade e<0)"
proof -
 have pairPQ: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 obtain c where negative: "\<forall>k n. (k,n)\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)) \<longrightarrow>
     ramified_weight 1 1 0(k,n)=int a \<longrightarrow> max_root_mult(cut_poly 1 0 P)\<le>n \<and> k-int n<0"
   using preliminary_horizontal_cut_negative_old_face_exact_pair[OF source pairPQ rectangleP orientation face]
     by blast
 obtain R S where minRS: "is_degree_minimal_counterexample_pair R S"
   and rectR: "is_subrectangular_at R a b" and rectS: "is_subrectangular_at S u v"
   and recover:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)"
   using degreeMinimal_horizontal_cut_recovers_pair[OF minimal rectangleP rectangleQ, where c=c]
     by blast
 have pairRS: "is_counterexample_pair R S" using minRS
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have R: "R\<in>weyl_algebra" using pairRS by (simp add: is_counterexample_pair_def)
 have allnegative: "pair_grade e<0" if member: "e\<in>biv_support(leading_form 1 0 R)" for e
 proof -
   have sourceR: "e\<in>biv_support(pbw_symbol R)" and ew: "pair_weight 1 0 e=v_degree 1 0 R"
     using member by (auto simp: leading_form_def weighted_component_support)
   have weight: "v_degree 1 0 R=int a" using subrectangular_v_degree[OF rectR] by blast
   have x: "fst e=a" using ew by (simp add: pair_weight_def weight)
   have lifted: "(int(fst e),snd e)\<in>ramified_pbw_support 1(polynomial_ramified_lift 1 R)"
     using polynomialRamifiedLift_support_iff_symbol[OF zero_less_one R, where k="int(fst e)" and j="snd e"] sourceR
     by (auto simp: prod.collapse)
   have cutmember:
     "(int(fst e),snd e)\<in>ramified_pbw_support 1(ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P))"
     using lifted by (simp only: recover)
   have top: "ramified_weight 1 1 0(int(fst e),snd e)=int a" by (simp add: ramified_weight_def x)
   have negative_at: "(int(fst e),snd e)\<in>ramified_pbw_support 1
     (ramified_cut_aut 1 1 0 c(polynomial_ramified_lift 1 P)) \<longrightarrow>
     ramified_weight 1 1 0(int(fst e),snd e)=int a \<longrightarrow>
     max_root_mult(cut_poly 1 0 P)\<le>snd e \<and> int(fst e)-int(snd e)<0"
     by (rule spec[OF spec[OF negative, of "int(fst e)"], of "snd e"])
   have point_bound: "max_root_mult(cut_poly 1 0 P)\<le>snd e \<and> int(fst e)-int(snd e)<0"
     by (rule mp[OF mp[OF negative_at cutmember] top])
   show ?thesis using conjunct2[OF point_bound] by (simp only: pair_grade_def)
 qed
 show ?thesis by (rule exI[of _ R], rule exI[of _ S]) (use minRS rectR rectS allnegative in blast)
qed

section \<open>GGV Two Root Standardization\<close>

lemma degreeMinimal_two_root_subrectangular_pair:
 fixes P Q::"complex poly_operator" and lam alpha beta::complex and u v::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and lam: "lam\<noteq>0" and distinct: "alpha\<noteq>beta" and u: "0<u" and v: "0<v"
   and diagonal: "total_degree P=u+v"
   and cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
 shows "\<exists>R S a b. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   0<a \<and> 0<b \<and> is_subrectangular_at R u v \<and> is_subrectangular_at S a b \<and> u*b=v*a"
proof -
 obtain R S where minRS: "is_degree_minimal_counterexample_pair R S"
   and degreeR: "total_degree R=total_degree P" and degreeS: "total_degree S=total_degree Q"
   and translate: "cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:alpha,1:]"
   using degreeMinimal_linear_cut_recovers_pair[OF minimal, where c=alpha] by blast
 let ?gamma="beta-alpha"
 have gamma: "?gamma\<noteq>0" using distinct by auto
 have pairRS: "is_counterexample_pair R S"
   using minRS by (simp add: is_degree_minimal_counterexample_pair_def)
 have R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using pairRS by (simp_all add: is_counterexample_pair_def)
 have alpha_shift: "pcompose ([:-alpha,1:]::complex poly) [:alpha,1:]=[:0,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have beta_shift: "pcompose ([:-beta,1:]::complex poly) [:alpha,1:]=[:-?gamma,1:]"
   by (simp add: pcompose_pCons pcompose_1 algebra_simps)
 have shifted: "cut_poly 1 1 R=[:lam:]*[:0,1:]^u*[:-?gamma,1:]^v"
   using translate
     by (simp add: cut pcompose_mult pcompose_smult native_pcompose_power alpha_shift beta_shift)
 have weight: "v_degree 1 1 R=int(0+u+v)"
   using counterexample_diagonal_weight_eq_total_degree[OF pairRS] degreeR diagonal by simp
 have face: "leading_form 1 1 R=[:[:lam:]:]*(biv_monom 1 0 1)^u*
   (biv_monom 1 0 1-[:[:?gamma:]:]*biv_monom 1 1 0)^v"
   using diagonal_face_eq_of_factored_cut[where P=R and lam=lam and alpha=0 and beta="?gamma" and a=0 and u=u and v=v, OF weight]
     shifted by simp
 let ?mu="lam*(-1)^u*(-?gamma)^v"
 have mu: "?mu\<noteq>0" using lam gamma by simp
 have reverse_difference: "alpha-beta= -(beta-alpha)" by simp
 have inverse_coefficient: "inverse (beta-alpha)*(alpha-beta)= -1"
   by (simp only: reverse_difference mult_minus_right left_inverse[OF gamma])
 have linear: "([:-1:]::complex poly)-[:?gamma:]*[:0,1:]=[:-?gamma:]*[:inverse ?gamma,1:]"
   by (rule poly_eqI) (simp add: gamma inverse_coefficient coeff_pCons' split: nat.splits)
 have Fcut: "cut_poly 1 1 (fourier_alg_hom R)=[:?mu:]*[:inverse ?gamma,1:]^v"
 proof -
   have coefficient_linear:
     "([:-1:]::complex poly)-smult ?gamma (monom 1 (Suc 0))=[:-1,alpha-beta:]"
     by (rule poly_eqI) (simp add: coeff_pCons' coeff_monom split: nat.splits)
   have evaluation: "cut_poly 1 1 (fourier_alg_hom R)=
     [:lam:]*([:-1:]::complex poly)^u*([:-1:]-[:?gamma:]*[:0,1:])^v"
     by (simp add: cut_fourier_diagonal_evaluation[OF R] face biv_monom_def poly_monom
         coefficient_linear)
   have constant_power: "([:z:]::complex poly)^m=[:z^m:]" for z::complex and m::nat
     by (induction m) (simp_all add: one_pCons)
   show ?thesis by (simp only: evaluation linear power_mult_distrib constant_power)
     (simp add: algebra_simps)
 qed
 have minF: "is_degree_minimal_counterexample_pair (fourier_alg_hom R) (fourier_alg_hom S)"
   by (rule degreeMinimal_fourier_preserved[OF minRS])
 have degreeF: "total_degree(fourier_alg_hom R)=u+v"
   by (simp only: totalDeg_fourier_eq[OF R] degreeR diagonal)
 obtain T U a b where minTU: "is_degree_minimal_counterexample_pair T U"
   and degreeT: "total_degree T=total_degree(fourier_alg_hom R)"
   and degreeU: "total_degree U=total_degree(fourier_alg_hom S)"
   and a: "0<a" and b: "0<b" and rectangleT: "is_subrectangular_at T u v"
   and rectangleU: "is_subrectangular_at U a b" and proportional: "u*b=v*a"
   using degreeMinimal_single_factor_subrectangular_pair[OF minF mu u v degreeF,
     where alpha="-inverse ?gamma"] Fcut by (simp; blast)
 show ?thesis by (intro exI[of _ T] exI[of _ U] exI[of _ a] exI[of _ b])
   (use minTU degreeT degreeU degreeR degreeS a b rectangleT rectangleU proportional
     in \<open>simp add: totalDeg_fourier_eq[OF R] totalDeg_fourier_eq[OF S]\<close>)
qed

section \<open>Positive Proportional Mate Descent\<close>

lemma preliminary_positive_singleton_finite_descent_both_rows:
 fixes P Q::"complex poly_operator" and sigma a b c d::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and sigma: "1\<le>sigma" and b: "0<b"
   and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> e=(a,b)"
   and Qbound: "\<And>e. e\<in>biv_support(pbw_symbol Q) \<Longrightarrow> snd e\<le>d"
   and Qpoint: "(c,d)\<in>biv_support(pbw_symbol Q)"
 shows "\<exists>R S. is_counterexample_pair R S \<and> total_degree R=a+b \<and>
   (a,b)\<in>biv_support(pbw_symbol R) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol R). snd e\<le>b) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol S). snd e\<le>d) \<and> (c,d)\<in>biv_support(pbw_symbol S)"
 using pair sigma member unique Qbound Qpoint
proof (induction sigma arbitrary: P Q rule: less_induct)
 case (less sigma)
 show ?case
 proof (cases "\<exists>e\<in>biv_support(pbw_symbol P). a+b<fst e+snd e")
   case True
   obtain tau R S where tau: "1<tau" and smaller: "tau<sigma" and RS: "is_counterexample_pair R S"
     and support: "biv_support(leading_form 1 (int tau) R)={(a,b)}"
     and bound: "\<forall>e\<in>biv_support(pbw_symbol S). snd e\<le>d"
     and retained: "(c,d)\<in>biv_support(pbw_symbol S)"
     using preliminary_positive_descent_shear_step_with_mate_row[OF source less.prems(1,2) b less.prems(3,4) True less.prems(5,6)]
       by blast
   have occupied: "(a,b)\<in>biv_support(leading_form 1 (int tau) R)" by (simp add: support)
   have only: "e=(a,b)" if "e\<in>biv_support(leading_form 1 (int tau) R)" for e
     using that by (simp add: support)
   show ?thesis by (rule less.IH[OF smaller RS _ occupied only _ retained]) (use tau bound in auto)
 next
   case False
   have raw: "(a,b)\<in>biv_support(pbw_symbol P)"
     using less.prems(3) by (simp add: leading_form_def weighted_component_support)
   have upper: "fst e+snd e\<le>a+b" if "e\<in>biv_support(pbw_symbol P)" for e using False that by auto
   have degree: "total_degree P=a+b" by (rule totalDeg_eq_of_support_sum_bound[OF raw upper])
   have ybound: "\<forall>e\<in>biv_support(pbw_symbol P). snd e\<le>b"
     by (rule preliminary_positive_last_point_y_bound[OF source less.prems(1,2,3) _ b])
        (use less.prems(4) in auto)
   show ?thesis
     by (intro exI[of _ P] exI[of _ Q]) (use less.prems(1,5,6) degree raw ybound in blast)
 qed
qed

lemma counterexample_proportional_top_rows_mate_totalDeg:
 fixes P Q::"complex poly_operator" and a b c d::nat
 assumes pair: "is_counterexample_pair P Q" and b: "0<b"
   and diagonal: "total_degree P=a+b" and point: "(a,b)\<in>biv_support(pbw_symbol P)"
   and Pbound: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd e\<le>b"
   and Qbound: "\<And>e. e\<in>biv_support(pbw_symbol Q) \<Longrightarrow> snd e\<le>d"
   and Qpoint: "(c,d)\<in>biv_support(pbw_symbol Q)" and proportional: "a*d=b*c"
 shows "total_degree Q=c+d"
proof -
 let ?R="leading_form 1 1 P" let ?S="leading_form 1 1 Q"
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have Ppos: "0<v_degree 1 1 P" by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Qpos: "0<v_degree 1 1 Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have Pweight: "v_degree 1 1 P=int(a+b)"
   by (simp only: counterexample_diagonal_weight_eq_total_degree[OF pair] diagonal)
 have facepoint: "(a,b)\<in>biv_support ?R"
   by (rule support_totalDeg_mem_diagonal_leadingForm[OF point]) (simp add: diagonal)
 have Rhom: "pair_weight 1 1 e=v_degree 1 1 P" if "e\<in>biv_support ?R" for e
   using that by (simp add: leading_form_def weighted_component_support)
 have Shom: "pair_weight 1 1 e=v_degree 1 1 Q" if "e\<in>biv_support ?S" for e
   using that by (simp add: leading_form_def weighted_component_support)
 have Rnz: "?R\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Ppos])
 have Snz: "?S\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Qpos])
 have zero: "biv_poisson ?S ?R=0"
   by (rule counterexample_leadingPoisson_zero_all_directions[OF pair direction])
 have anti: "biv_poisson ?R ?S= -biv_poisson ?S ?R" by (simp add: biv_poisson_def algebra_simps)
 have bracket: "biv_poisson ?R ?S=0" by (simp only: anti zero minus_zero)
 have weight_nonzero: "(1::int)\<noteq>0 \<or> (1::int)\<noteq>0" by simp
 obtain x y where x: "x\<in>biv_support ?R" and y: "y\<in>biv_support ?S"
   and minimum: "\<forall>e\<in>biv_support ?R. pair_weight 1 (-1) x\<le>pair_weight 1 (-1) e"
   and determinant: "(of_nat(snd x)::complex)* of_nat(fst y)- of_nat(fst x)* of_nat(snd y)=0"
   using poisson_homogeneous_support_endpoints_collinear[OF weight_nonzero Rhom Shom Rnz Snz bracket]
     by blast
 have sumx: "int(fst x)+int(snd x)=int a+int b"
   using Rhom[OF x] by (simp add: pair_weight_def Pweight)
 have minimum_at_corner: "pair_weight 1 (-1) x\<le>pair_weight 1 (-1) (a,b)"
   by (rule bspec[OF minimum facepoint])
 have perpendicular: "int(fst x)-int(snd x)\<le>int a-int b"
   using minimum_at_corner by (simp add: pair_weight_def)
 have rawx: "x\<in>biv_support(pbw_symbol P)" using x
   by (simp add: leading_form_def weighted_component_support)
 have xb: "snd x\<le>b" by (rule Pbound[OF rawx])
 have fstx: "fst x=a" and sndx: "snd x=b" using sumx perpendicular xb by arith+
 have cast: "(of_nat(b*fst y)::complex)= of_nat(a*snd y)"
   using determinant by (simp add: fstx sndx)
 have det: "b*fst y=a*snd y" using cast by (simp only: of_nat_eq_iff)
 have sumy: "int(fst y)+int(snd y)=v_degree 1 1 Q"
   using Shom[OF y] by (simp add: pair_weight_def)
 have degreeQ: "total_degree Q=fst y+snd y"
   using sumy
     counterexample_diagonal_weight_eq_total_degree[OF isCounterexamplePair_swap_neg[OF pair]]
     by simp
 have rawy: "y\<in>biv_support(pbw_symbol Q)" using y
   by (simp add: leading_form_def weighted_component_support)
 have yd: "snd y\<le>d" by (rule Qbound[OF rawy])
 have axbound: "a*snd y\<le>a*d" by (rule mult_left_mono[OF yd]) simp
 have productbound: "b*fst y\<le>b*c"
   using axbound by (simp only: det proportional)
 have xc: "fst y\<le>c" using productbound b by simp
 have upper: "total_degree Q\<le>c+d" using degreeQ xc yd by arith
 have lower: "c+d\<le>total_degree Q" using support_total_degree_bound[OF Qpoint] by simp
 show ?thesis by (rule antisym[OF upper lower])
qed

lemma preliminary_positive_proportional_finite_descent_both_degrees:
 fixes P Q::"complex poly_operator" and sigma a b c d::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and sigma: "1\<le>sigma" and b: "0<b"
   and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> e=(a,b)"
   and Qbound: "\<And>e. e\<in>biv_support(pbw_symbol Q) \<Longrightarrow> snd e\<le>d"
   and Qpoint: "(c,d)\<in>biv_support(pbw_symbol Q)" and proportional: "a*d=b*c"
 shows "\<exists>R S. is_counterexample_pair R S \<and> total_degree R=a+b \<and> total_degree S=c+d"
proof -
 obtain R S where RS: "is_counterexample_pair R S" and Rdegree: "total_degree R=a+b"
   and Rpoint: "(a,b)\<in>biv_support(pbw_symbol R)"
   and Rbound: "\<forall>e\<in>biv_support(pbw_symbol R). snd e\<le>b"
   and Sbound: "\<forall>e\<in>biv_support(pbw_symbol S). snd e\<le>d"
   and Spoint: "(c,d)\<in>biv_support(pbw_symbol S)"
   using preliminary_positive_singleton_finite_descent_both_rows[OF source pair sigma b member unique Qbound Qpoint]
     by blast
 have Sdegree: "total_degree S=c+d"
   by (rule counterexample_proportional_top_rows_mate_totalDeg[OF RS b Rdegree Rpoint _ _ Spoint proportional])
     (use Rbound Sbound in blast)+
 show ?thesis using RS Rdegree Sdegree by blast
qed

section \<open>Positive Singleton Mate Face\<close>

lemma counterexample_positive_singleton_proportional_mate:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes pair: "is_counterexample_pair P Q"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> e=(a,b)"
   and sigma: "1\<le>sigma" and b: "0<b"
 shows "\<exists>c d::nat. 0<d \<and> a*d=b*c \<and>
   biv_support(leading_form 1 (int sigma) Q)={(c,d)} \<and>
   v_degree 1 (int sigma) Q=int(c+sigma*d)"
proof -
 let ?R="leading_form 1 (int sigma) P"
 let ?S="leading_form 1 (int sigma) Q"
 have direction: "is_direction 1 (int sigma)" by (simp add: is_direction_def)
 have Ppos: "0<v_degree 1 (int sigma) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Qpos: "0<v_degree 1 (int sigma) Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have Rnz: "?R\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Ppos])
 have Snz: "?S\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Qpos])
 have Rhom: "pair_weight 1 (int sigma) e=v_degree 1 (int sigma) P" if "e\<in>biv_support ?R" for e
   using that by (simp add: leading_form_def weighted_component_support)
 have Shom: "pair_weight 1 (int sigma) e=v_degree 1 (int sigma) Q" if "e\<in>biv_support ?S" for e
   using that by (simp add: leading_form_def weighted_component_support)
 have bracket: "biv_poisson ?S ?R=0"
   by (rule counterexample_leadingPoisson_zero_all_directions[OF pair direction])
 have weight_nonzero: "(1::int)\<noteq>0 \<or> int sigma\<noteq>0" by simp
 obtain u v r t where u: "u\<in>biv_support ?S" and v: "v\<in>biv_support ?S"
   and r: "r\<in>biv_support ?R" and t: "t\<in>biv_support ?R"
   and maximum: "\<forall>e\<in>biv_support ?S. pair_weight (int sigma) (-1) e\<le>pair_weight (int sigma) (-1) u"
   and minimum: "\<forall>e\<in>biv_support ?S. pair_weight (int sigma) (-1) v\<le>pair_weight (int sigma) (-1) e"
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
 have sumu: "int(fst u)+int sigma*int(snd u)=v_degree 1 (int sigma) Q"
   using Shom[OF u] by (simp add: pair_weight_def mult.commute)
 have sumv: "int(fst v)+int sigma*int(snd v)=v_degree 1 (int sigma) Q"
   using Shom[OF v] by (simp add: pair_weight_def mult.commute)
 have cancel: "(int a+int sigma*int b)*(int(snd u)-int(snd v))=0"
 proof -
   have "(int a+int sigma*int b)*(int(snd u)-int(snd v))=
     int b*((int(fst u)+int sigma*int(snd u))-(int(fst v)+int sigma*int(snd v)))+
     (int a*int(snd u)-int b*int(fst u))-(int a*int(snd v)-int b*int(fst v))"
     by (simp add: algebra_simps)
   also have "...=0" by (simp only: sumu sumv zu zv diff_self mult_zero_right add_0)
   finally show ?thesis .
 qed
 have sigma_positive: "0<int sigma" using sigma by simp
 have b_positive: "0<int b" using b by simp
 have product_positive: "0<int sigma*int b" by (rule mult_pos_pos[OF sigma_positive b_positive])
 have coefficient_nonzero: "int a+int sigma*int b\<noteq>0" using product_positive by arith
 have yeq: "snd u=snd v" using cancel by (simp add: coefficient_nonzero)
 have xeq: "fst u=fst v" using sumu sumv yeq by simp
 have uv: "u=v" by (rule prod_eqI[OF xeq yeq])
 have singleton: "e=u" if e: "e\<in>biv_support ?S" for e
 proof (rule exponent_eq_of_weights_eq_of_perp_eq[OF weight_nonzero])
   show "pair_weight 1 (int sigma) e=pair_weight 1 (int sigma) u"
     by (simp only: Shom[OF e] Shom[OF u])
   show "pair_weight (int sigma) (-1) e=pair_weight (int sigma) (-1) u"
     using maximum minimum e uv by (intro antisym) blast+
 qed
 have ypos: "0<snd u"
 proof (rule ccontr)
   assume "\<not>0<snd u" then have zero: "snd u=0" by arith
   have "fst u=0" using prop_u b zero by simp
   then show False using sumu Qpos zero by simp
 qed
 have support: "biv_support ?S={(fst u,snd u)}"
 proof (rule Set.set_eqI)
   fix e
   show "e\<in>biv_support ?S \<longleftrightarrow> e\<in>{(fst u,snd u)}"
   proof
     assume member: "e\<in>biv_support ?S"
     have equal: "e=u" by (rule singleton[OF member])
     show "e\<in>{(fst u,snd u)}" by (simp only: equal prod.collapse singleton_iff)
   next
     assume member: "e\<in>{(fst u,snd u)}"
     have equal: "e=u" using member by (simp only: prod.collapse singleton_iff)
     show "e\<in>biv_support ?S" by (simp only: equal u)
   qed
 qed
 have weight: "v_degree 1 (int sigma) Q=int(fst u+sigma*snd u)" using sumu by simp
 show ?thesis by (rule exI[of _ "fst u"], rule exI[of _ "snd u"])
   (use ypos prop_u support weight in blast)
qed

lemma counterexample_positive_singleton_finite_descent_pair:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes pair: "is_counterexample_pair P Q" and sigma: "1\<le>sigma" and b: "0<b"
   and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> e=(a,b)"
 shows "\<exists>c d R S. 0<d \<and> a*d=b*c \<and> v_degree 1 (int sigma) Q=int(c+sigma*d) \<and>
   is_counterexample_pair R S \<and> total_degree R=a+b \<and> total_degree S=c+d"
proof -
 obtain c d where d: "0<d" and proportional: "a*d=b*c"
   and support: "biv_support(leading_form 1 (int sigma) Q)={(c,d)}"
   and weight: "v_degree 1 (int sigma) Q=int(c+sigma*d)"
   using counterexample_positive_singleton_proportional_mate[OF pair unique sigma b] by blast
 have point: "(c,d)\<in>biv_support(leading_form 1 (int sigma) Q)" by (simp add: support)
 have only: "e=(c,d)" if "e\<in>biv_support(leading_form 1 (int sigma) Q)" for e
   using that by (simp add: support)
 have bound: "\<forall>e\<in>biv_support(pbw_symbol Q). snd e\<le>d"
   by (rule preliminary_positive_last_point_y_bound[OF preliminary_companion_from_actual_GGV_companion
     isCounterexamplePair_swap_neg[OF pair] sigma point _ d]) (use only in auto)
 have rawpoint: "(c,d)\<in>biv_support(pbw_symbol Q)" using point
   by (simp add: leading_form_def weighted_component_support)
 obtain R S where RS: "is_counterexample_pair R S" and Rdegree: "total_degree R=a+b" and Sdegree: "total_degree S=c+d"
   using preliminary_positive_proportional_finite_descent_both_degrees[OF preliminary_companion_from_actual_GGV_companion
     pair sigma b member unique _ rawpoint proportional] bound by blast
 show ?thesis using d proportional weight RS Rdegree Sdegree by blast
qed

section \<open>GGV Proportional Descent Exclusion\<close>

lemma proportional_positive_degree_gcd_drop:
 fixes sigma a b c d::nat
 assumes slope: "1<sigma" and positive: "0<b" and proportional: "a*d=b*c"
 shows "gcd (a+b) (c+d)<gcd (a+sigma*b) (c+sigma*d)"
proof -
 have scaled: "sigma*(a*d)=sigma*(b*c)" by (rule arg_cong[OF proportional])
 have ratio: "(a+sigma*b)*(c+d)=(a+b)*(c+sigma*d)"
   using proportional scaled by (simp add: algebra_simps)
 have scale: "(a+b)*gcd (a+sigma*b) (c+sigma*d)=
   (a+sigma*b)*gcd (a+b) (c+d)"
 proof -
   have "(a+b)*gcd (a+sigma*b) (c+sigma*d)=
     gcd ((a+b)*(a+sigma*b)) ((a+b)*(c+sigma*d))"
     by (simp only: gcd_mult_left; simp)
   also have "...=gcd ((a+sigma*b)*(a+b)) ((a+sigma*b)*(c+d))"
     by (simp only: ratio[symmetric] mult.commute[of "a+b" "a+sigma*b"])
   also have "...=(a+sigma*b)*gcd (a+b) (c+d)" by (simp only: gcd_mult_left; simp)
   finally show ?thesis .
 qed
 have gcd_positive: "0<gcd (a+b) (c+d)" using positive by simp
 have increase: "b<sigma*b"
   using mult_strict_right_mono[OF slope positive] by simp
 have degree_increase: "a+b<a+sigma*b" using increase by arith
 show ?thesis
 proof (rule ccontr)
   assume "\<not>gcd (a+b) (c+d)<gcd (a+sigma*b) (c+sigma*d)"
   then have le: "gcd (a+sigma*b) (c+sigma*d)\<le>gcd (a+b) (c+d)" by arith
   have weak: "(a+b)*gcd (a+sigma*b) (c+sigma*d)\<le>(a+b)*gcd (a+b) (c+d)"
     by (rule mult_left_mono[OF le]) simp
   have strict: "(a+b)*gcd (a+b) (c+d)<(a+sigma*b)*gcd (a+b) (c+d)"
     by (rule mult_strict_right_mono[OF degree_increase gcd_positive])
   show False using weak strict scale by arith
 qed
qed

lemma degreeMinimal_proportional_positive_descent_impossible:
 fixes P Q R S::"complex poly_operator" and sigma a b::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and recovered: "is_counterexample_pair R S" and sigma: "1<sigma" and b: "0<b"
   and Pdegree: "total_degree P=a+sigma*b"
   and Qdegree: "total_degree Q=nat(v_degree 1 (int sigma) S)"
   and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) R)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) R) \<Longrightarrow> e=(a,b)"
 shows False
proof -
 have slope: "1\<le>sigma" using sigma by arith
 obtain c d T U where d: "0<d" and proportional: "a*d=b*c"
   and weight: "v_degree 1 (int sigma) S=int(c+sigma*d)"
   and pair: "is_counterexample_pair T U"
   and Tdegree: "total_degree T=a+b" and Udegree: "total_degree U=c+d"
   using counterexample_positive_singleton_finite_descent_pair[OF recovered slope b member unique]
     by blast
 have Qtotal: "total_degree Q=c+sigma*d" by (simp only: Qdegree weight nat_int)
 have least: "gcd(total_degree P)(total_degree Q)\<le>gcd(total_degree T)(total_degree U)"
   using minimal pair by (simp add: is_degree_minimal_counterexample_pair_def)
 have drop: "gcd (a+b) (c+d)<gcd (a+sigma*b) (c+sigma*d)"
   by (rule proportional_positive_degree_gcd_drop[OF sigma b proportional])
 show False using least drop by (simp only: Pdegree Qtotal Tdegree Udegree; arith)
qed

section \<open>GGV Positive Face Minimal Exclusion\<close>

lemma positive_cut_constant_totalDeg:
 fixes P::"complex poly_operator" and sigma N::nat
 assumes sigma: "1\<le>sigma" and degree: "v_degree 1 (int sigma) P=int N"
   and constant_coefficient: "coeff(cut_poly 1 (int sigma) P) 0\<noteq>0"
 shows "total_degree P=N"
proof -
 have weight: "pair_weight 1 (int sigma) (N,0)=v_degree 1 (int sigma) P"
   by (simp add: pair_weight_def degree)
 have coefficient: "biv_coeff (leading_form 1 (int sigma) P) N 0\<noteq>0"
   using constant_coefficient
     by (simp only: cutPoly_coeff_at_face_point[OF zero_less_one weight]; simp)
 have face: "(N,0)\<in>biv_support(leading_form 1 (int sigma) P)"
   using coefficient by (simp add: biv_support_def)
 have face_data: "(N,0)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol P).
     rationalNewtonWeight (of_int(int sigma)/ of_int(1::int)) e\<le>
     rationalNewtonWeight (of_int(int sigma)/ of_int(1::int)) (N,0))"
   by (rule iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma="int sigma" and a="(N,0)", OF zero_less_one] face])
 have raw: "(N,0)\<in>biv_support(pbw_symbol P)" by (rule conjunct1[OF face_data])
 have bound: "\<forall>e\<in>biv_support(pbw_symbol P). rationalNewtonWeight (of_nat sigma) e\<le> of_nat N"
   using conjunct2[OF face_data] by (simp add: rationalNewtonWeight_def)
 have upper: "fst e+snd e\<le>N" if e: "e\<in>biv_support(pbw_symbol P)" for e
 proof -
   have slope: "(1::rat)\<le> of_nat sigma" using sigma by simp
   have nonnegative: "(0::rat)\<le> of_nat(snd e)" by simp
   have monotone: "(of_nat(snd e)::rat)\<le> of_nat sigma* of_nat(snd e)"
     using mult_right_mono[OF slope nonnegative] by simp
   have weighted: "(of_nat(fst e)+ of_nat sigma* of_nat(snd e)::rat)\<le> of_nat N"
     using bound e by (simp add: rationalNewtonWeight_def)
   have "(of_nat(fst e+snd e)::rat)\<le> of_nat N"
     using weighted monotone by (simp only: of_nat_add; arith)
   then show ?thesis by (simp only: of_nat_le_iff)
 qed
 have upper_native: "fst e+snd e\<le>N+0" if member: "e\<in>biv_support(pbw_symbol P)" for e
   using upper[OF member] by simp
 show ?thesis
   using totalDeg_eq_of_support_sum_bound[where P=P and a=N and b=0, OF raw upper_native] by simp
qed

lemma polynomial_cut_inverse_translation:
 fixes p q::"complex poly" and alpha::complex
 assumes translate: "q=pcompose p [:alpha,1:]"
 shows "p=pcompose q [:-alpha,1:]"
 by (simp add: translate pcompose_assoc[symmetric] pcompose_pCons)

lemma bivariate_singleton_support_eq_monomial:
 fixes p::"complex bivariate"
 assumes support: "biv_support p={(a,b)}"
 shows "p=biv_monom (biv_coeff p a b) a b"
proof (rule poly_eqI)
 fix j show "coeff p j=coeff (biv_monom (biv_coeff p a b) a b) j"
 proof (rule poly_eqI)
   fix i
   have zero: "(i,j)\<noteq>(a,b) \<Longrightarrow> biv_coeff p i j=0"
   proof -
     assume different: "(i,j)\<noteq>(a,b)"
     have nonmember: "(i,j)\<notin>biv_support p" using different by (simp only: support; blast)
     show "biv_coeff p i j=0"
       using nonmember by (simp only: biv_support_def mem_Collect_eq fst_conv snd_conv not_not)
   qed
   show "coeff (coeff p j) i=coeff (coeff (biv_monom (biv_coeff p a b) a b) j) i"
     using zero by (auto simp: biv_coeff_def biv_monom_def coeff_monom prod_eq_iff)
 qed
qed

lemma degreeMinimal_positive_face_impossible:
 fixes P Q::"complex poly_operator" and sigma::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and sigma: "1<sigma" and face: "in_direction 1 (int sigma) P"
 shows False
proof -
 have pair: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have slope: "1\<le>sigma" using sigma by arith
 obtain lam alpha a b where lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0" and b: "1\<le>b"
   and Pweight: "v_degree 1 (int sigma) P=int(a+sigma*b)"
   and Pshape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^b"
   using preliminary_positive_face_binomial[OF preliminary_companion_from_actual_GGV_companion pair sigma face]
     by blast
 have bp: "0<b" using b by arith
 have Pcut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^b"
   by (rule positive_binomial_face_cut[OF Pshape])
 have Pconstant: "coeff(cut_poly 1 (int sigma) P) 0\<noteq>0"
   by (simp only: poly_0_coeff_0[symmetric]) (simp add: Pcut lam alpha)
 have Pdegree: "total_degree P=a+sigma*b"
   by (rule positive_cut_constant_totalDeg[OF slope Pweight Pconstant])
 obtain R S where RS: "is_counterexample_pair R S"
   and recoverR:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 P)"
   and recoverS:
     "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 (int sigma) alpha (polynomial_ramified_lift 1 Q)"
   using polynomial_monomial_cut_recovers_polynomial_counterexample[OF pair, where sigma=sigma and c=alpha]
     by blast
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using pair RS by (simp_all add: is_counterexample_pair_def)
 have direction: "is_direction 1 (int sigma)" by (simp add: is_direction_def)
 have Ppos: "0<v_degree 1 (int sigma) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Rpos: "0<v_degree 1 (int sigma) R"
   by (rule counterexample_vDeg_pos_all_directions[OF RS direction])
 have Qpos: "0<v_degree 1 (int sigma) Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have Spos: "0<v_degree 1 (int sigma) S"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF RS] direction])
 have Pnz: "P\<noteq>0" using Ppos by auto
 have Qnz: "Q\<noteq>0" using Qpos by auto
 have Rt: "v_degree 1 (int sigma) R=v_degree 1 (int sigma) P \<and>
   cut_poly 1 (int sigma) R=pcompose (cut_poly 1 (int sigma) P) [:alpha,1:]"
   by (rule polynomial_monomial_cut_weight_and_translate[OF P R Pnz Ppos Rpos recoverR])
 have affine: "pcompose ([:-alpha,1:]::complex poly) [:alpha,1:]=[:0,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have Rcut: "cut_poly 1 (int sigma) R=[:lam:]*[:0,1:]^b"
   using conjunct2[OF Rt] by (simp add: Pcut pcompose_smult native_pcompose_power affine)
 have Rweight: "v_degree 1 (int sigma) R=int(a+sigma*b)" using Rt Pweight by simp
 have Rshape: "leading_form 1 (int sigma) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b"
   using positive_face_eq_of_linear_power_cut[OF Rweight, where lam=lam and alpha=0] Rcut by simp
 have Rsupport: "biv_support(leading_form 1 (int sigma) R)={(a,b)}"
   by (simp only: Rshape weighted_monomial_support[OF lam])
 have Rpoint: "(a,b)\<in>biv_support(leading_form 1 (int sigma) R)" by (simp add: Rsupport)
 have Runique: "e=(a,b)" if "e\<in>biv_support(leading_form 1 (int sigma) R)" for e
   using that by (simp add: Rsupport)
 obtain c d where d: "0<d" and Ssupport: "biv_support(leading_form 1 (int sigma) S)={(c,d)}"
   and Sweight: "v_degree 1 (int sigma) S=int(c+sigma*d)"
   using counterexample_positive_singleton_proportional_mate[OF RS Runique slope bp] by blast
 let ?mu="biv_coeff (leading_form 1 (int sigma) S) c d"
 have Smember: "(c,d)\<in>biv_support(leading_form 1 (int sigma) S)" by (simp add: Ssupport)
 have mu: "?mu\<noteq>0" using Smember by (simp add: biv_support_def)
 have Smono: "leading_form 1 (int sigma) S=biv_monom ?mu c d"
   by (rule bivariate_singleton_support_eq_monomial[OF Ssupport])
 have Sshape: "leading_form 1 (int sigma) S=[:[:?mu:]:]*(biv_monom 1 1 0)^c*(biv_monom 1 0 1)^d"
   by (rule trans[OF Smono native_weighted_monomial_eq[symmetric]])
 have Sbinomial: "leading_form 1 (int sigma) S=[:[:?mu:]:]*(biv_monom 1 1 0)^c*
   (biv_monom 1 0 1-[:[:(0::complex):]:]*(biv_monom 1 1 0)^sigma)^d"
   by (simp only: pCons_0_0 mult_zero_left diff_zero; rule Sshape)
 have Scut: "cut_poly 1 (int sigma) S=[:?mu:]*[:0,1:]^d"
   using positive_binomial_face_cut[where P=S and sigma=sigma and a=c and k=d and lam="?mu" and alpha=0,
     OF Sbinomial] by (simp only: minus_zero)
 have St: "v_degree 1 (int sigma) S=v_degree 1 (int sigma) Q \<and>
   cut_poly 1 (int sigma) S=pcompose (cut_poly 1 (int sigma) Q) [:alpha,1:]"
   by (rule polynomial_monomial_cut_weight_and_translate[OF Q S Qnz Qpos Spos recoverS])
 have inverse_cut: "cut_poly 1 (int sigma) Q=pcompose (cut_poly 1 (int sigma) S) [:-alpha,1:]"
   by (rule polynomial_cut_inverse_translation[where p="cut_poly 1 (int sigma) Q" and
     q="cut_poly 1 (int sigma) S" and alpha=alpha, OF conjunct2[OF St]])
 have X_inverse: "pcompose ([:0,1:]::complex poly) [:-alpha,1:]=[:-alpha,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have inverse_monomial: "pcompose ([:z:]*[:0,1:]^d) [:-alpha,1:]=[:z:]*[:-alpha,1:]^d"
   for z::complex
   by (simp add: pcompose_smult native_pcompose_power X_inverse)
 have translated_back: "pcompose (cut_poly 1 (int sigma) S) [:-alpha,1:]=[:?mu:]*[:-alpha,1:]^d"
   by (simp only: Scut inverse_monomial)
 have Qcut: "cut_poly 1 (int sigma) Q=[:?mu:]*[:-alpha,1:]^d"
   by (rule trans[OF inverse_cut translated_back])
 have Qconstant: "coeff(cut_poly 1 (int sigma) Q) 0\<noteq>0"
   by (simp only: poly_0_coeff_0[symmetric]) (simp add: Qcut mu alpha)
 have Qweight: "v_degree 1 (int sigma) Q=int(c+sigma*d)" using St Sweight by simp
 have Qdegree_nat: "total_degree Q=c+sigma*d"
   by (rule positive_cut_constant_totalDeg[OF slope Qweight Qconstant])
 have mate_weight_nat: "nat(v_degree 1 (int sigma) S)=c+sigma*d"
   by (simp only: Sweight nat_int)
 have Qdegree: "total_degree Q=nat(v_degree 1 (int sigma) S)"
   by (rule trans[OF Qdegree_nat mate_weight_nat[symmetric]])
 show False
   by (rule degreeMinimal_proportional_positive_descent_impossible[OF minimal RS sigma bp Pdegree Qdegree Rpoint Runique])
qed

lemma degreeMinimal_diagonal_axis_singleton_impossible:
 fixes P Q::"complex poly_operator" and n::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and member: "(n,0)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(n,0)"
 shows False
proof -
 have pair: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 obtain sigma where sigma: "1<sigma" and face: "in_direction 1 (int sigma) P"
   using preliminary_axis_diagonal_positive_face[OF preliminary_companion_from_actual_GGV_companion pair member unique]
     by blast
 show False by (rule degreeMinimal_positive_face_impossible[OF minimal sigma face])
qed

section \<open>GGV Pure Linear Minimal Exclusion\<close>

lemma degreeMinimal_diagonal_y_power_impossible:
 fixes P Q::"complex poly_operator" and lam::complex and b::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q" and lam: "lam\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b"
 shows False
proof -
 have pair: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have original: "biv_support(leading_form 1 1 P)={(0,b)}"
   using weighted_monomial_support[OF lam, where a=0 and b=b] shape by simp
 have total: "total_degree P=b"
   using diagonal_face_point_total_degree[where P=P and e="(0,b)"] original by simp
 have only: "e=(0,b)" if "e\<in>biv_support(leading_form 1 1 P)" for e using original that by simp
 have positive: "0<b"
   using counterexample_vDeg_pos_all_directions[OF pair, where rho=1 and sigma=1]
     counterexample_diagonal_weight_eq_total_degree[OF pair] total by (simp add: is_direction_def)
 have diagonal: "total_degree P=0+b" using total by simp
 have positive_sum: "0<0+b" using positive by simp
 have fourier_data: "(b,0)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)). e=(b,0))"
   by (rule fourier_diagonal_face_unique[where P=P and a=0 and b=b,
     OF P diagonal positive_sum only])
 have Fourier: "(b,0)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
   by (rule conjunct1[OF fourier_data])
 have Fourier_only: "e=(b,0)"
   if member: "e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))" for e
   by (rule bspec[OF conjunct2[OF fourier_data] member])
 show False by (rule degreeMinimal_diagonal_axis_singleton_impossible[OF
   degreeMinimal_fourier_preserved[OF minimal] Fourier Fourier_only])
qed

lemma degreeMinimal_pure_linear_diagonal_impossible:
 fixes P Q::"complex poly_operator" and lam alpha::complex and b::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q" and lam: "lam\<noteq>0"
   and degree: "total_degree P=b" and cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^b"
 shows False
proof -
 obtain R S where minRS: "is_degree_minimal_counterexample_pair R S"
   and degreeR: "total_degree R=total_degree P"
   and translate: "cut_poly 1 1 R=pcompose (cut_poly 1 1 P) [:alpha,1:]"
   using degreeMinimal_linear_cut_recovers_pair[OF minimal, where c=alpha] by blast
 have pairRS: "is_counterexample_pair R S" using minRS
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have affine: "pcompose ([:-alpha,1:]::complex poly) [:alpha,1:]=[:0,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have Rcut: "cut_poly 1 1 R=[:lam:]*[:0,1:]^b"
   by (simp add: translate cut pcompose_smult native_pcompose_power affine)
 have Rweight: "v_degree 1 1 R=int(0+1*b)"
   using counterexample_diagonal_weight_eq_total_degree[OF pairRS] degreeR degree by simp
 have native_weight: "v_degree 1 (int(1::nat)) R=int(0+1*b)" using Rweight by simp
 have native_cut: "cut_poly 1 (int(1::nat)) R=[:lam:]*[:- (0::complex),1:]^b" using Rcut by simp
 have Rshape: "leading_form 1 1 R=[:[:lam:]:]*(biv_monom 1 0 1)^b"
   using positive_face_eq_of_linear_power_cut[where P=R and lam=lam and alpha=0 and sigma=1 and a=0 and k=b,
     OF native_weight native_cut] by simp
 show False by (rule degreeMinimal_diagonal_y_power_impossible[OF minRS lam Rshape])
qed

section \<open>GGV Minimal Standardization\<close>

lemma degreeMinimal_subrectangular_pair:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<exists>R S a b u v. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   0<a \<and> 0<b \<and> 0<u \<and> 0<v \<and>
   is_subrectangular_at R a b \<and> is_subrectangular_at S u v \<and> a*v=b*u"
proof -
 obtain R S where minRS: "is_degree_minimal_counterexample_pair R S"
   and Rdegree: "total_degree R=total_degree P" and Sdegree: "total_degree S=total_degree Q"
   and full: "degree(cut_poly 1 1 R)=total_degree R"
   using degreeMinimal_full_degree_diagonal_cut_pair[OF minimal] by blast
 have pairRS: "is_counterexample_pair R S" using minRS
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have alternatives: "(\<exists>lam::complex. lam\<noteq>0 \<and> cut_poly 1 1 R=[:lam:]) \<or>
   (\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and> cut_poly 1 1 R=[:lam:]*[:-alpha,1:]^k) \<or>
   (\<exists>lam alpha beta::complex. \<exists>a b::nat. lam\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>a \<and> 1\<le>b \<and>
     cut_poly 1 1 R=[:lam:]*[:-alpha,1:]^a*[:-beta,1:]^b)"
   by (rule preliminary_diagonal_cut_factorization[OF preliminary_companion_from_actual_GGV_companion pairRS])
 from alternatives show ?thesis
 proof (elim disjE)
   assume constant_case: "\<exists>lam::complex. lam\<noteq>0 \<and> cut_poly 1 1 R=[:lam:]"
   obtain lam where cut: "cut_poly 1 1 R=[:lam:]" using constant_case by blast
   have zero: "total_degree R=0" using full by (simp add: cut)
   have direction: "is_direction 1 1" by (simp add: is_direction_def)
   have positive: "0<v_degree 1 1 R"
     by (rule counterexample_vDeg_pos_all_directions[OF pairRS direction])
   show ?thesis using positive
     by (simp only: counterexample_diagonal_weight_eq_total_degree[OF pairRS] zero; simp)
 next
   assume pure: "\<exists>lam alpha::complex. \<exists>k::nat. lam\<noteq>0 \<and> 1\<le>k \<and> cut_poly 1 1 R=[:lam:]*[:-alpha,1:]^k"
   obtain lam alpha k where lam: "lam\<noteq>0" and cut: "cut_poly 1 1 R=[:lam:]*[:-alpha,1:]^k"
     using pure by blast
   have degree: "total_degree R=k" using full by (simp add: cut lam degree_linear_power)
   show ?thesis
     by (rule FalseE[OF degreeMinimal_pure_linear_diagonal_impossible[OF minRS lam degree cut]])
 next
   assume two: "\<exists>lam alpha beta::complex. \<exists>a b::nat. lam\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>a \<and> 1\<le>b \<and>
     cut_poly 1 1 R=[:lam:]*[:-alpha,1:]^a*[:-beta,1:]^b"
   obtain lam alpha beta a b where lam: "lam\<noteq>0" and distinct: "alpha\<noteq>beta" and amin: "1\<le>a" and bmin: "1\<le>b"
     and cut: "cut_poly 1 1 R=[:lam:]*[:-alpha,1:]^a*[:-beta,1:]^b" using two by blast
   have ap: "0<a" and bp: "0<b" using amin bmin by arith+
   have degree: "total_degree R=a+b" using full
     by (simp add: cut lam degree_mult_eq degree_linear_power)
   obtain T U u v where minTU: "is_degree_minimal_counterexample_pair T U"
     and Tdegree: "total_degree T=total_degree R" and Udegree: "total_degree U=total_degree S"
     and up: "0<u" and vp: "0<v" and rectangleT: "is_subrectangular_at T a b"
     and rectangleU: "is_subrectangular_at U u v" and proportional: "a*v=b*u"
     using degreeMinimal_two_root_subrectangular_pair[OF minRS lam distinct ap bp degree cut]
       by blast
   have TdegreeP: "total_degree T=total_degree P" by (simp only: Tdegree Rdegree)
   have UdegreeQ: "total_degree U=total_degree Q" by (simp only: Udegree Sdegree)
   show ?thesis
     by (rule exI[of _ T], rule exI[of _ U], rule exI[of _ a], rule exI[of _ b], rule exI[of _ u],
         rule exI[of _ v])
     (use minTU TdegreeP UdegreeQ ap bp up vp rectangleT rectangleU proportional in blast)
 qed
qed

lemma degreeMinimal_oriented_subrectangular_pair:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<exists>R S a b u v. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   0<a \<and> a<b \<and> 0<u \<and> 0<v \<and>
   is_subrectangular_at R a b \<and> is_subrectangular_at S u v \<and> a*v=b*u"
proof -
 obtain R S a b u v where minRS: "is_degree_minimal_counterexample_pair R S"
   and Rdegree: "total_degree R=total_degree P" and Sdegree: "total_degree S=total_degree Q"
   and ap: "0<a" and bp: "0<b" and up: "0<u" and vp: "0<v"
   and rectangleR: "is_subrectangular_at R a b" and rectangleS: "is_subrectangular_at S u v"
   and proportional: "a*v=b*u"
   using degreeMinimal_subrectangular_pair[OF minimal] by blast
 have pairRS: "is_counterexample_pair R S" using minRS
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using pairRS by (simp_all add: is_counterexample_pair_def)
 have positive: "0<a+b" using ap by arith
 have unequal: "a\<noteq>b"
   by (rule counterexample_subrectangular_corner_not_diagonal[OF preliminary_companion_from_actual_GGV_companion pairRS rectangleR positive])
 show ?thesis
 proof (cases "a<b")
   case True show ?thesis
     by (rule exI[of _ R], rule exI[of _ S], rule exI[of _ a], rule exI[of _ b], rule exI[of _ u],
         rule exI[of _ v])
     (use minRS Rdegree Sdegree ap True up vp rectangleR rectangleS proportional in blast)
 next
   case False
   have oriented: "b<a" using False unequal by arith
   have positiveS: "0<u+v" using up by arith
   have minF: "is_degree_minimal_counterexample_pair (fourier_alg_hom R) (fourier_alg_hom S)"
     by (rule degreeMinimal_fourier_preserved[OF minRS])
   have rectangleFR: "is_subrectangular_at (fourier_alg_hom R) b a"
     by (rule subrectangular_fourier_at[OF R rectangleR positive])
   have rectangleFS: "is_subrectangular_at (fourier_alg_hom S) v u"
     by (rule subrectangular_fourier_at[OF S rectangleS positiveS])
   show ?thesis
     by (rule exI[of _ "fourier_alg_hom R"], rule exI[of _ "fourier_alg_hom S"], rule exI[of _ b],
         rule exI[of _ a], rule exI[of _ v], rule exI[of _ u])
     (use minF Rdegree Sdegree bp oriented vp up rectangleFR rectangleFS proportional
       in \<open>simp add: totalDeg_fourier_eq[OF R] totalDeg_fourier_eq[OF S]\<close>)
 qed
qed

section \<open>GGV Minimal Crossing Pair\<close>

lemma subrectangular_horizontal_negative_of_no_dir:
 fixes P::"complex poly_operator"
 assumes rectangle: "is_subrectangular_at P a b" and orientation: "a<b"
   and noface: "\<not>in_direction 1 0 P"
   and member: "e\<in>biv_support(leading_form 1 0 P)"
 shows "pair_grade e<0"
proof -
 have corner: "(a,b)\<in>biv_support(leading_form 1 0 P)"
   by (rule subrectangular_corner_mem_horizontal[OF rectangle])
 have card: "card(biv_support(leading_form 1 0 P))\<le>1" using noface by (simp add: in_direction_def)
 have equal: "e=(a,b)"
 proof (rule ccontr)
   assume distinct: "e\<noteq>(a,b)"
   have subset: "{e,(a,b)}\<subseteq>biv_support(leading_form 1 0 P)" using member corner by auto
   have "card {e,(a,b)}\<le>card(biv_support(leading_form 1 0 P))"
     by (rule card_mono[OF finite_biv_support subset])
   then show False using card distinct by simp
 qed
 show ?thesis using orientation by (simp add: equal pair_grade_def)
qed

lemma degreeMinimal_negative_horizontal_pair:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<exists>R S a b u v. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   0<a \<and> a<b \<and> 0<u \<and> 0<v \<and> is_subrectangular_at R a b \<and>
   is_subrectangular_at S u v \<and> a*v=b*u \<and>
   (\<forall>e\<in>biv_support(leading_form 1 0 R). pair_grade e<0)"
proof -
 obtain T U a b u v where minTU: "is_degree_minimal_counterexample_pair T U"
   and Td: "total_degree T=total_degree P" and Ud: "total_degree U=total_degree Q"
   and ap: "0<a" and orient: "a<b" and up: "0<u" and vp: "0<v"
   and rectT: "is_subrectangular_at T a b"
   and rectU: "is_subrectangular_at U u v" and proportional: "a*v=b*u"
   using degreeMinimal_oriented_subrectangular_pair[OF minimal] by blast
 show ?thesis
 proof (cases "in_direction 1 0 T")
   case True
   obtain R S where minRS: "is_degree_minimal_counterexample_pair R S"
     and rectR: "is_subrectangular_at R a b" and rectS: "is_subrectangular_at S u v"
     and terminal: "\<forall>e\<in>biv_support(leading_form 1 0 R). pair_grade e<0"
     using preliminary_degreeMinimal_horizontal_standardization[OF preliminary_companion_from_actual_GGV_companion minTU rectT rectU orient True]
       by blast
   have pairTU: "is_counterexample_pair T U" and pairRS: "is_counterexample_pair R S"
     using minTU minRS by (simp_all add: is_degree_minimal_counterexample_pair_def)
   have T: "T\<in>weyl_algebra" and U: "U\<in>weyl_algebra" and R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
     using pairTU pairRS by (auto simp: is_counterexample_pair_def)
   have Rd: "total_degree R=total_degree P"
     by (simp only: subrectangular_totalDeg_eq[OF R rectR]
         subrectangular_totalDeg_eq[OF T rectT, symmetric] Td)
   have Sd: "total_degree S=total_degree Q"
     by (simp only: subrectangular_totalDeg_eq[OF S rectS]
         subrectangular_totalDeg_eq[OF U rectU, symmetric] Ud)
   show ?thesis
     by (rule exI[of _ R], rule exI[of _ S], rule exI[of _ a], rule exI[of _ b], rule exI[of _ u],
         rule exI[of _ v])
     (use minRS Rd Sd ap orient up vp rectR rectS proportional terminal in blast)
 next
   case False
   have terminal: "\<forall>e\<in>biv_support(leading_form 1 0 T). pair_grade e<0"
     by (intro ballI) (rule subrectangular_horizontal_negative_of_no_dir[OF rectT orient False])
   show ?thesis
     by (rule exI[of _ T], rule exI[of _ U], rule exI[of _ a], rule exI[of _ b], rule exI[of _ u],
         rule exI[of _ v])
     (use minTU Td Ud ap orient up vp rectT rectU proportional terminal in blast)
 qed
qed

lemma degreeMinimal_strict_crossing_pair:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<exists>R S a b u v j rho s e f. is_degree_minimal_counterexample_pair R S \<and>
   total_degree R=total_degree P \<and> total_degree S=total_degree Q \<and>
   0<a \<and> a<b \<and> 0<u \<and> 0<v \<and> is_subrectangular_at R a b \<and> is_subrectangular_at S u v \<and> a*v=b*u \<and>
   (\<forall>x\<in>biv_support(leading_form 1 0 R). pair_grade x<0) \<and>
   j<length(ggv_ordered_negative_face_slopes R) \<and> 0<rho \<and> 0<s \<and>
   is_direction (int rho) (-int s) \<and> ggv_ordered_negative_face_slopes R!j=(of_int(-int s)/ of_int(int rho)::rat) \<and>
   in_direction (int rho) (-int s) R \<and> in_direction (int rho) (-int s) S \<and>
   e\<in>biv_support(leading_form (int rho) (-int s) R) \<and> f\<in>biv_support(leading_form (int rho) (-int s) R) \<and>
   (\<forall>x\<in>biv_support(leading_form (int rho) (-int s) R). snd e\<le>snd x) \<and>
   (\<forall>x\<in>biv_support(leading_form (int rho) (-int s) R). snd x\<le>snd f) \<and> 0<pair_grade e \<and> pair_grade f<0"
proof -
 obtain R S a b u v where minRS: "is_degree_minimal_counterexample_pair R S"
   and Rd: "total_degree R=total_degree P" and Sd: "total_degree S=total_degree Q"
   and ap: "0<a" and orient: "a<b" and up: "0<u" and vp: "0<v"
   and rectR: "is_subrectangular_at R a b"
   and rectS: "is_subrectangular_at S u v" and proportional: "a*v=b*u"
   and terminal: "\<forall>x\<in>biv_support(leading_form 1 0 R). pair_grade x<0"
   using degreeMinimal_negative_horizontal_pair[OF minimal] by blast
 have pairRS: "is_counterexample_pair R S" using minRS
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have negative: "pair_grade x<0" if "x\<in>biv_support(leading_form 1 0 R)" for x
   using terminal that by blast
 have crossing: "\<exists>j rho s e f. j<length(ggv_ordered_negative_face_slopes R) \<and> 0<rho \<and> 0<s \<and>
   is_direction (int rho) (-int s) \<and> ggv_ordered_negative_face_slopes R!j=(of_int(-int s)/ of_int(int rho)::rat) \<and>
   in_direction (int rho) (-int s) R \<and> in_direction (int rho) (-int s) S \<and>
   e\<in>biv_support(leading_form (int rho) (-int s) R) \<and> f\<in>biv_support(leading_form (int rho) (-int s) R) \<and>
   (\<forall>x\<in>biv_support(leading_form (int rho) (-int s) R). snd e\<le>snd x) \<and>
   (\<forall>x\<in>biv_support(leading_form (int rho) (-int s) R). snd x\<le>snd f) \<and> 0<pair_grade e \<and> pair_grade f<0"
   by (rule counterexample_ordered_strict_crossing_of_terminal[OF preliminary_companion_from_actual_GGV_companion pairRS negative])
 show ?thesis
   by (rule exI[of _ R], rule exI[of _ S], rule exI[of _ a], rule exI[of _ b], rule exI[of _ u],
       rule exI[of _ v])
   (use minRS Rd Sd ap orient up vp rectR rectS proportional terminal crossing in blast)
qed

section \<open>Small Crossing Data Assembly\<close>

lemma degreeMinimal_small_degree_crossing_data:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
   and small: "gcd(total_degree P)(total_degree Q)\<le>15"
 shows "\<exists>H. ggv_small_degree_crossing_data P Q H"
proof - 
 obtain A B a b c e j rho s E G where minAB: "is_degree_minimal_counterexample_pair A B"
   and degreeA: "total_degree A = total_degree P" and degreeB: "total_degree B = total_degree Q"
   and a: "0 < a" and rectA: "is_subrectangular_at A a b" and rectB: "is_subrectangular_at B c e"
   and rectangle_proportional: "a * e = b * c"
   and index: "j < length(ggv_ordered_negative_face_slopes A)"
   and rho: "0 < rho" and s: "0 < s" and direction: "is_direction(int rho)( - int s)"
   and entry: "ggv_ordered_negative_face_slopes A!j = (of_int( - int s) / of_int(int rho)::rat)"
   and faceA: "in_direction(int rho)( - int s) A" and faceB: "in_direction(int rho)( - int s) B"
   and E: "E\<in>biv_support(leading_form(int rho)( - int s) A)"
   and G: "G\<in>biv_support(leading_form(int rho)( - int s) A)"
   and Emin: "\<And>x. x\<in>biv_support(leading_form(int rho)( - int s) A) \<Longrightarrow> snd E\<le>snd x"
   and Gmax: "\<And>x. x\<in>biv_support(leading_form(int rho)( - int s) A) \<Longrightarrow> snd x\<le>snd G"
   and Epos: "0 < pair_grade E" and Gneg: "pair_grade G < 0"
   using degreeMinimal_strict_crossing_pair[where P = P and Q = Q, OF minimal] by blast
 obtain d n R nu mu w where d: "1 < d" and n: "1 < n" and primitive: "coprime d n"
   and Ad: "total_degree A = d * gcd(total_degree A)(total_degree B)"
   and Bd: "total_degree B = n * gcd(total_degree A)(total_degree B)"
   and R: "R\<noteq>0" and nu: "nu\<noteq>0" and mu: "mu\<noteq>0"
   and Rhom: "weighted_homogeneous(int rho)( - int s) w R"
   and weight: "v_degree(int rho)( - int s) A = int d * w"
   and Af: "leading_form(int rho)( - int s) A = [:[:nu:]:] * R^d"
   and Bf: "leading_form(int rho)( - int s) B = [:[:mu:]:] * R^n"
   using degreeMinimal_subrectangular_negative_common_root[where P = A and Q = B and rho = rho and s = s and j = j and a = a and b = b and u = c and v = e, OF minAB rho direction index entry a rectA rectB rectangle_proportional]
     by blast
 have pairAB: "is_counterexample_pair A B" using minAB
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have A: "A\<in>weyl_algebra" using pairAB by (simp add: is_counterexample_pair_def)
 have dp: "0 < d" using d by arith
 have Rhom_pointwise: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight(int rho)( - int s) x = w"
   using Rhom unfolding weighted_homogeneous_def by blast
 have Af_scalar: "leading_form(int rho)( - int s) A = smult [:nu:] (R^d)" using Af by simp
 obtain u v r t where endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
   and max: "\<forall>x\<in>biv_support R. fst x\<le>u" and min: "\<forall>x\<in>biv_support R. r\<le>fst x"
   and tr: "t < r" and uv: "u < v" and ru: "r < u"
   and bounded: "u + v\<le>gcd(total_degree A)(total_degree B)"
   using negative_face_root_crossing_and_gcd_bound[where P = A and Q = B and R = R and nu = nu and rho = rho and s = s and m = d and w = w and e = E and f = G, OF A rho s dp R nu Rhom_pointwise Af_scalar Ad E G Emin Gmax Epos Gneg]
     by blast
 have smallroot: "u + v\<le>15" using bounded small by (simp only: degreeA degreeB; arith)
 have maximum_root: "\<And>x. x\<in>biv_support R \<Longrightarrow> fst x\<le>u" by (rule bspec[OF max])
 have companion_available: "\<exists>F::complex bivariate. \<exists>f1 f2 h::nat.
   weighted_homogeneous(int rho)( - int s)(int rho - int s) F \<and>
   biv_poisson R F = R \<and> (1,1)\<in>biv_support F \<and>
   (f1,f2)\<in>biv_support F \<and> (\<forall>x\<in>biv_support F. fst x\<le>f1) \<and>
   2\<le>f1 \<and> f1 * v = f2 * u \<and> gcd(f1 - 1)(f2 - 1) = 1 \<and>
   2\<le>h \<and> t\<le>h \<and> v = t + rho * h \<and>
   rho * r + (h - t) * s = rho * h - 1"
 proof (rule counterexample_crossing_root_small_degree_coordinates[
     where P = A and Q = B and R = R and nu = nu and rho = rho and s = s
       and m = d and u = u and v = v and r = r and t = t and w = w])
   show "is_counterexample_pair A B" by (rule pairAB)
   show "0 < s" by (rule s)
   show "0 < d" by (rule dp)
   show "is_direction(int rho)( - int s)" by (rule direction)
   show "R\<noteq>0" by (rule R)
   show "nu\<noteq>0" by (rule nu)
   show "weighted_homogeneous(int rho)( - int s) w R" by (rule Rhom)
   show "leading_form(int rho)( - int s) A = [:[:nu:]:] * R^d" by (rule Af)
   show "(u,v)\<in>biv_support R" by (rule endpt)
   show "(r,t)\<in>biv_support R" by (rule start)
   show "\<And>x. x\<in>biv_support R \<Longrightarrow> fst x\<le>u" by (rule maximum_root)
   show "t < r" by (rule tr)
   show "u < v" by (rule uv)
   show "r < u" by (rule ru)
   show "u + v\<le>15" by (rule smallroot)
 qed
 obtain F f1 f2 h where companion_facts: "(weighted_homogeneous(int rho)( - int s)(int rho - int s) F) \<and>
   (biv_poisson R F = R) \<and>
   ((1,1)\<in>biv_support F) \<and>
   ((f1,f2)\<in>biv_support F) \<and>
   (\<forall>x\<in>biv_support F. fst x\<le>f1) \<and>
   (2\<le>f1) \<and>
   (f1 * v = f2 * u) \<and>
   (gcd(f1 - 1)(f2 - 1) = 1) \<and>
   (2\<le>h) \<and>
   (t\<le>h) \<and>
   (v = t + rho * h) \<and>
   (rho * r + (h - t) * s = rho * h - 1)"
   using companion_available
 proof (elim exE)
   fix F::"complex bivariate" and f1 f2 h::nat
   assume tuple: "(weighted_homogeneous(int rho)( - int s)(int rho - int s) F) \<and>
   (biv_poisson R F = R) \<and>
   ((1,1)\<in>biv_support F) \<and>
   ((f1,f2)\<in>biv_support F) \<and>
   (\<forall>x\<in>biv_support F. fst x\<le>f1) \<and>
   (2\<le>f1) \<and>
   (f1 * v = f2 * u) \<and>
   (gcd(f1 - 1)(f2 - 1) = 1) \<and>
   (2\<le>h) \<and>
   (t\<le>h) \<and>
   (v = t + rho * h) \<and>
   (rho * r + (h - t) * s = rho * h - 1)"
   show thesis by (rule that[OF tuple])
 qed
 have Fhom: "weighted_homogeneous(int rho)( - int s)(int rho - int s) F"
   by (rule conjunct1[OF companion_facts])
 have bracket: "biv_poisson R F = R" by (rule conjunct1[OF conjunct2[OF companion_facts]])
 have base: "(1,1)\<in>biv_support F"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF companion_facts]]])
 have Fend: "(f1,f2)\<in>biv_support F"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]])
 have Fmax: "\<forall>x\<in>biv_support F. fst x\<le>f1"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]])
 have first: "2\<le>f1"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]])
 have proportional: "f1 * v = f2 * u"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]]])
 have step: "gcd(f1 - 1)(f2 - 1) = 1"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]]]])
 have h: "2\<le>h"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]]]]])
 have th: "t\<le>h"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]]]]]])
 have vh: "v = t + rho * h"
   by (rule conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]]]]]]])
 have corner: "rho * r + (h - t) * s = rho * h - 1"
   by (rule conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF companion_facts]]]]]]]]]]])
 let ?H = "\<lparr>ggv_left = A,ggv_right = B,ggv_rho = rho,ggv_s = s,ggv_d = d,ggv_n = n,
   ggv_u = u,ggv_v = v,ggv_r = r,ggv_t = t,ggv_h = h,ggv_f1 = f1,ggv_f2 = f2,
   ggv_root = R,ggv_companion = F,ggv_nu = nu,ggv_mu = mu,ggv_weight = w\<rparr>"
 have actual: "ggv_small_degree_crossing_data P Q ?H"
   using minAB degreeA degreeB rho s direction faceA faceB d n primitive R nu mu Rhom Af Bf weight
     endpt start max min tr uv ru smallroot Fhom bracket base Fend Fmax first proportional step h th vh corner
   by (simp add: ggv_small_degree_crossing_data_def)
 show ?thesis by (rule exI[of _ ?H], rule actual)
qed

end
