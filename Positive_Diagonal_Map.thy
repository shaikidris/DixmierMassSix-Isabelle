theory Positive_Diagonal_Map
  imports Positive_Shear_Descent Diagonal_Binomial_Dispatch Polynomial_Cut_Recovery
    Positive_Fourier_Rectangle
begin

text \<open>Positive binomial mass bounds, shear mate descent, axis negative/positive
horizontal masses, and universal diagonal case map.\<close>

section \<open>Positive Binomial Mass Bound\<close>

lemma preliminary_positive_binomial_mass_ge_ten:
 fixes P Q::"complex poly_operator" and sigma a b::nat and lam alpha::complex
 assumes source: "GGVPreliminaryCompanionInput"
 and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
 and pair: "is_counterexample_pair P Q" and sigma: "1<sigma" and less: "a<b"
 and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
 and degree: "v_degree 1 (int sigma) P=int(a+sigma*b)"
 and shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^b"
 shows "10\<le>weyl_mass P"
proof -
 have cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^b"
   by (rule positive_binomial_face_cut[OF shape])
 obtain R S where RS: "is_counterexample_pair R S"
 and mono: "leading_form 1 (int sigma) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b"
   using polynomial_root_shear_monomial_face[OF pair degree cut] by blast
 have support: "biv_support(leading_form 1 (int sigma) R)={(a,b)}"
   by (simp only: mono weighted_monomial_support[OF lam])
 have point: "(a,b)\<in>biv_support(leading_form 1 (int sigma) R)" by (simp add: support)
 have unique: "d=(a,b)" if "d\<in>biv_support(leading_form 1 (int sigma) R)" for d
   using that by (simp add: support)
 have sigmale: "1\<le>sigma" using sigma by arith
 have bp: "0<b" using less by arith
 obtain T U where TU: "is_counterexample_pair T U" and total: "total_degree T=a+b"
   using preliminary_positive_singleton_finite_descent[OF source RS sigmale bp point unique]
     by blast
 have large: "16\<le>a+b" using bound[OF TU] total by simp
 have nz: "cut_poly 1 (int sigma) P\<noteq>0" using lam by (simp add: cut)
 have divides: "([:0,1:]-[:alpha:])^b dvd cut_poly 1 (int sigma) P"
   by (rule dvdI[where k="[:lam:]"]) (simp add: cut mult.commute)
 have terms: "b<termCount(cut_poly 1 (int sigma) P)"
   by (rule pow_dvd_imp_lt_termCount[OF nz alpha divides])
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have mass: "termCount(cut_poly 1 (int sigma) P)\<le>weyl_mass P"
   by (rule cutPoly_termCount_le_mass[OF P]) simp
 show ?thesis using less large terms mass by arith
qed

lemma preliminary_positive_binomial_mass_of_negative_top_boundary:
 fixes P Q::"complex poly_operator" and sigma a b::nat and lam alpha::complex and e::"nat\<times>nat"
 assumes source: "GGVPreliminaryCompanionInput"
 and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
 and pair: "is_counterexample_pair P Q" and sigma: "1<sigma" and bp: "0<b"
 and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
 and degree: "v_degree 1 (int sigma) P=int(a+sigma*b)"
 and shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^b"
 and e: "e\<in>biv_support(pbw_symbol P)"
 and ey: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d\<le>snd e"
 and ex: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d=snd e \<Longrightarrow> fst d\<le>fst e"
 and negative: "pair_grade e<0"
 shows "10\<le>weyl_mass P"
proof -
 have sigmale: "1\<le>sigma" using sigma by arith
 have boundary: "(a,b)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol P). snd d\<le>b) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol P). snd d=b \<longrightarrow> fst d\<le>a)"
   by (rule preliminary_positive_binomial_top_boundary[OF source pair sigmale bp lam degree shape])
 have point: "(a,b)\<in>biv_support(pbw_symbol P)" using boundary by blast
 have eqy: "snd e=b" using boundary e ey[OF point] by auto
 have eqx: "fst e=a" using boundary e eqy ex[OF point] by auto
 have less: "a<b" using negative by (simp add: pair_grade_def eqx eqy)
 show ?thesis
   by (rule preliminary_positive_binomial_mass_ge_ten[OF source bound pair sigma less lam alpha degree shape])
qed

section \<open>Positive Shear Mate Descent\<close>

lemma preliminary_positive_descent_shear_step_with_mate_row:
 fixes P Q::"complex poly_operator" and sigma a b c d::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and sigma: "1\<le>sigma" and b: "0<b"
   and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> e=(a,b)"
   and bad: "\<exists>e\<in>biv_support(pbw_symbol P). a+b<fst e+snd e"
   and Qbound: "\<And>e. e\<in>biv_support(pbw_symbol Q) \<Longrightarrow> snd e\<le>d"
   and Qpoint: "(c,d)\<in>biv_support(pbw_symbol Q)"
 shows "\<exists>tau R S. 1<tau \<and> tau<sigma \<and> is_counterexample_pair R S \<and>
   biv_support(leading_form 1 (int tau) R)={(a,b)} \<and>
   (\<forall>e\<in>biv_support(pbw_symbol S). snd e\<le>d) \<and> (c,d)\<in>biv_support(pbw_symbol S)"
proof -
 have upper: "\<forall>e\<in>biv_support(pbw_symbol P). snd e\<le>b"
   by (rule preliminary_positive_last_point_y_bound[OF source pair sigma member _ b])
      (use unique in auto)
 obtain tau where tau: "1<tau" and smaller: "tau<sigma"
   and face: "in_direction 1 (int tau) P" and point: "(a,b)\<in>biv_support(leading_form 1 (int tau) P)"
   using preliminary_positive_singleton_next_integer_face[OF source pair sigma b member unique bad]
     by blast
 obtain lam alpha where lam: "lam\<noteq>0"
   and degree: "v_degree 1 (int tau) P=int(a+tau*b)"
   and shape: "leading_form 1 (int tau) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^tau)^b"
   using preliminary_positive_binomial_at_top_point[OF source pair tau face point] upper by blast
 obtain R S where RS: "is_counterexample_pair R S"
   and recoverR:
     "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 (int tau) alpha (polynomial_ramified_lift 1 P)"
   and recoverS:
     "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 (int tau) alpha (polynomial_ramified_lift 1 Q)"
   using polynomial_monomial_cut_recovers_polynomial_counterexample[OF pair, where sigma=tau and c=alpha]
     by blast
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using pair RS by (simp_all add: is_counterexample_pair_def)
 have direction: "is_direction 1 (int tau)" by (simp add: is_direction_def)
 have Ppositive: "0<v_degree 1 (int tau) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Rpositive: "0<v_degree 1 (int tau) R"
   by (rule counterexample_vDeg_pos_all_directions[OF RS direction])
 have Pnz: "P\<noteq>0" using Ppositive by auto
 have transport: "v_degree 1 (int tau) R=v_degree 1 (int tau) P \<and>
   cut_poly 1 (int tau) R=pcompose (cut_poly 1 (int tau) P) [:alpha,1:]"
   by (rule polynomial_monomial_cut_weight_and_translate[OF P R Pnz Ppositive Rpositive recoverR])
 have oldcut: "cut_poly 1 (int tau) P=[:lam:]*[:-alpha,1:]^b"
   by (rule positive_binomial_face_cut[OF shape])
 have affine: "pcompose ([:-alpha,1:]::complex poly) [:alpha,1:]=[:0,1:]"
   by (simp add: pcompose_pCons pcompose_1)
 have newcut: "cut_poly 1 (int tau) R=[:lam:]*[:0,1:]^b"
   using conjunct2[OF transport] by (simp add: oldcut pcompose_smult native_pcompose_power affine)
 have Rdegree: "v_degree 1 (int tau) R=int(a+tau*b)" using transport degree by simp
 have mono: "leading_form 1 (int tau) R=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b"
   using positive_face_eq_of_linear_power_cut[OF Rdegree, where lam=lam and alpha=0] newcut by simp
 have support: "biv_support(leading_form 1 (int tau) R)={(a,b)}"
   by (simp only: mono weighted_monomial_support[OF lam])
 have bound: "\<forall>e\<in>biv_support(pbw_symbol S). snd e\<le>d"
   using polynomial_cut_preserves_y_bound_and_top_row[OF Q S Qbound recoverS] by blast
 have retained: "(c,d)\<in>biv_support(pbw_symbol S)"
   by (rule polynomial_cut_preserves_top_row_point[OF Q S Qbound Qpoint recoverS])
 show ?thesis by (intro exI[of _ tau] exI[of _ R] exI[of _ S])
   (use tau smaller RS support bound retained in blast)
qed

lemma preliminary_positive_singleton_finite_descent_with_mate_row:
 fixes P Q::"complex poly_operator" and sigma a b c d::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and sigma: "1\<le>sigma" and b: "0<b"
   and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> e=(a,b)"
   and Qbound: "\<And>e. e\<in>biv_support(pbw_symbol Q) \<Longrightarrow> snd e\<le>d"
   and Qpoint: "(c,d)\<in>biv_support(pbw_symbol Q)"
 shows "\<exists>R S. is_counterexample_pair R S \<and> total_degree R=a+b \<and>
   (a,b)\<in>biv_support(pbw_symbol R) \<and>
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
   have bound: "\<forall>e\<in>biv_support(pbw_symbol Q). snd e\<le>d"
     by (intro ballI) (rule less.prems(5))
   show ?thesis
   proof (rule exI[of _ P], rule exI[of _ Q], intro conjI)
     show "is_counterexample_pair P Q" by (rule less.prems(1))
     show "total_degree P=a+b" by (rule degree)
     show "(a,b)\<in>biv_support(pbw_symbol P)" by (rule raw)
     show "\<forall>e\<in>biv_support(pbw_symbol Q). snd e\<le>d" by (rule bound)
     show "(c,d)\<in>biv_support(pbw_symbol Q)" by (rule less.prems(6))
   qed
 qed
qed

section \<open>Axis Negative Top Mass\<close>

lemma preliminary_axis_diagonal_negative_top_mass_ge_ten:
 fixes P Q::"complex poly_operator" and n::nat and e::"nat\<times>nat"
 assumes source: "GGVPreliminaryCompanionInput"
 and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
 and pair: "is_counterexample_pair P Q"
 and member: "(n,0)\<in>biv_support(leading_form 1 1 P)"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> d=(n,0)"
 and e: "e\<in>biv_support(pbw_symbol P)"
 and ey: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d\<le>snd e"
 and ex: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d=snd e \<Longrightarrow> fst d\<le>fst e"
 and negative: "pair_grade e<0"
 shows "10\<le>weyl_mass P"
proof -
 obtain sigma where sigma: "1<sigma" and face: "in_direction 1 (int sigma) P"
   using preliminary_axis_diagonal_positive_face[OF source pair member unique] by blast
 obtain lam alpha a b where lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0" and b: "1\<le>b"
 and degree: "v_degree 1 (int sigma) P=int(a+sigma*b)"
 and shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^b"
   using preliminary_positive_face_binomial[OF source pair sigma face] by blast
 have bp: "0<b" using b by arith
 show ?thesis
   by (rule preliminary_positive_binomial_mass_of_negative_top_boundary[OF source bound pair sigma bp lam alpha degree shape e ey ex negative])
qed

section \<open>Y Axis Positive Horizontal Mass\<close>

lemma preliminary_y_axis_positive_horizontal_mass_ge_ten:
 fixes P Q::"complex poly_operator" and n a b::nat
 assumes source: "GGVPreliminaryCompanionInput"
 and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
 and pair: "is_counterexample_pair P Q" and degree: "total_degree P=n"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> d=(0,n)"
 and point: "(a,b)\<in>biv_support(pbw_symbol P)"
 and hx: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d\<le>a"
 and hy: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d=a \<Longrightarrow> snd d\<le>b"
 and positive: "b<a"
 shows "10\<le>weyl_mass P"
proof -
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have n: "0<n" using bound[OF pair] degree by arith
 have d: "total_degree P=0+n" using degree by simp
 have np: "0<0+n" using n by simp
 have diagonal: "(n,0)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)) \<and>
   (\<forall>d\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)). d=(n,0))"
   by (rule fourier_diagonal_face_unique[OF P d np unique])
 have ap: "0<a" using positive by arith
 have fpoint: "(b,a)\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
   by (rule fourier_rightmost_column_endpoint_mem[OF P ap point hx hy])
 have fbounds: "(\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d\<le>a) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d=a \<longrightarrow> fst d\<le>b)"
   by (rule fourier_rightmost_column_boundary_bounds[OF P hx hy])
 have fpair: "is_counterexample_pair (fourier_alg_hom P)(fourier_alg_hom Q)"
   by (rule isCounterexamplePair_fourier[OF pair])
 have negative: "pair_grade (b,a)<0" using positive by (simp add: pair_grade_def)
 have fmem: "(n,0)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))" using diagonal by blast
 have funique: "d=(n,0)" if "d\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))" for d
   using diagonal that by blast
 have fy: "snd d\<le>snd(b,a)" if "d\<in>biv_support(pbw_symbol(fourier_alg_hom P))" for d
   using fbounds that by auto
 have fx: "fst d\<le>fst(b,a)"
   if "d\<in>biv_support(pbw_symbol(fourier_alg_hom P))" and "snd d=snd(b,a)" for d
   using fbounds that by auto
 have mass: "10\<le>weyl_mass(fourier_alg_hom P)"
   by (rule preliminary_axis_diagonal_negative_top_mass_ge_ten[OF source bound fpair fmem funique fpoint fy fx negative])
 show ?thesis using mass by (simp only: mass_fourierAlgHom[OF P])
qed

lemma preliminary_y_axis_positive_horizontal_caseAlternative:
 fixes P Q::"complex poly_operator" and n a b::nat
 assumes source: "GGVPreliminaryCompanionInput"
 and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
 and pair: "is_counterexample_pair P Q" and degree: "total_degree P=n"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> d=(0,n)"
 and point: "(a,b)\<in>biv_support(pbw_symbol P)"
 and hx: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d\<le>a"
 and hy: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d=a \<Longrightarrow> snd d\<le>b"
 and positive: "b<a"
 shows "case_alternative P"
proof -
 have mass: "10\<le>weyl_mass P"
   by (rule preliminary_y_axis_positive_horizontal_mass_ge_ten[OF source bound pair degree unique point hx hy positive])
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have linearP: "poly_linear P" by (rule weyl_linear[OF P])
 show ?thesis using mass linearP by (simp add: case_alternative_def)
qed

section \<open>Universal Diagonal Case Map\<close>

text \<open>Source composition using the imported positive-axis producer. This
file introduces no replacement premise for that producer.\<close>

lemma preliminary_y_axis_diagonal_caseAlternative:
 fixes P Q::"complex poly_operator" and n::nat
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and degree: "total_degree P=n"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(0,n)"
   and nozero: "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow>
     (\<And>d. d\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> snd d\<le>snd e) \<Longrightarrow> pair_grade e\<noteq>0"
 shows "case_alternative P"
proof -
 have direction: "is_direction 1 0" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 0 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have nonempty: "biv_support(leading_form 1 0 P)\<noteq>{}"
   using global_leading_form_nonzero_of_positive_degree[OF positive] by simp
 have maximum_member:
   "Max(snd ` biv_support(leading_form 1 0 P))\<in>snd ` biv_support(leading_form 1 0 P)"
   by (rule Max_in) (use nonempty in auto)
 obtain e where e: "e\<in>biv_support(leading_form 1 0 P)" and maximum:
   "snd e=Max(snd ` biv_support(leading_form 1 0 P))"
 proof (rule imageE[OF maximum_member])
  fix e assume e: "e\<in>biv_support(leading_form 1 0 P)" and eq: "Max(snd ` biv_support(leading_form 1 0 P))=snd e"
  show thesis by (rule that[OF e eq[symmetric]])
 qed
 have last: "snd d\<le>snd e" if "d\<in>biv_support(leading_form 1 0 P)" for d
   by (simp only: maximum; rule Max_ge) (simp, rule imageI[OF that])
 have face_data: "e\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 d\<le>rationalNewtonWeight 0 e)"
   using iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma=0 and a=e, OF zero_less_one] e]
   by (simp only: of_int_0 of_int_1 div_0; blast)
 have raw: "e\<in>biv_support(pbw_symbol P)" by (rule conjunct1[OF face_data])
 have maximal: "\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 d\<le>rationalNewtonWeight 0 e"
   by (rule conjunct2[OF face_data])
 have xbound: "fst d\<le>fst e" if "d\<in>biv_support(pbw_symbol P)" for d
   using maximal that by (simp add: rationalNewtonWeight_def)
 have ybound: "snd d\<le>snd e" if d: "d\<in>biv_support(pbw_symbol P)" and x: "fst d=fst e" for d
 proof -
   have maximald: "\<forall>c\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 c\<le>rationalNewtonWeight 0 d"
     using maximal x by (simp add: rationalNewtonWeight_def)
   have horizontal: "d\<in>biv_support(leading_form 1 0 P)"
     by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma=0, OF zero_less_one];
       simp only: of_int_0 of_int_1 div_0; rule conjI[OF d maximald])
   show ?thesis by (rule last[OF horizontal])
 qed
 show ?thesis
 proof (cases "pair_grade e<0")
   case True
   show ?thesis
     by (rule preliminary_horizontal_negative_point_caseAlternative[OF source pair])
        (use e True in blast)
 next
   case False
   have positive: "0<pair_grade e" using nozero[OF e last] False by arith
   have order: "snd e<fst e" using positive by (simp add: pair_grade_def)
   have rawpair: "(fst e,snd e)\<in>biv_support(pbw_symbol P)" using raw by simp
   show ?thesis
     by (rule preliminary_y_axis_positive_horizontal_caseAlternative[OF source bound pair degree unique rawpair xbound ybound order])
 qed
qed

lemma preliminary_y_axis_diagonal_caseAlternative_of_companion:
 fixes P Q::"complex poly_operator" and n::nat
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and degree: "total_degree P=n"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(0,n)"
 shows "case_alternative P"
proof -
 have nozero: "pair_grade e\<noteq>0"
   if e: "e\<in>biv_support(leading_form 1 0 P)"
   and maximal: "\<And>d. d\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> snd d\<le>snd e" for e
   by (rule preliminary_horizontal_max_y_grade_ne_zero[where P=P and Q=Q and e=e, OF source pair e maximal])
 show ?thesis
   by (rule preliminary_y_axis_diagonal_caseAlternative[where P=P and Q=Q and n=n, OF source bound pair degree unique nozero])
qed

lemma preliminary_singleton_diagonal_complete_caseSplit:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and degree: "total_degree P=a+b"
   and member: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof (cases "a=0")
 case True
 have d: "total_degree P=b" using degree True by simp
 have u: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(0,b)" using unique True by simp
 have alternative: "case_alternative P"
   by (rule preliminary_y_axis_diagonal_caseAlternative_of_companion[where P=P and Q=Q and n=b, OF source bound pair d u])
 show ?thesis by (rule disjI1[OF alternative])
next
 case False
 note a_nonzero = False
 show ?thesis
 proof (cases "b=0")
   case True
   have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
   have positive: "0<a+b" using a_nonzero by arith
   have fu: "\<And>e. e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)) \<Longrightarrow> e=(0,a)"
     using fourier_diagonal_face_unique[OF carrier degree positive unique] True by auto
   have fd: "total_degree (fourier_alg_hom P)=a"
     using totalDeg_fourier_eq[OF carrier] degree True by simp
   have fp: "is_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
     by (rule isCounterexamplePair_fourier[OF pair])
   have alternative: "case_alternative(fourier_alg_hom P)"
     by (rule preliminary_y_axis_diagonal_caseAlternative_of_companion[
       where P="fourier_alg_hom P" and Q="fourier_alg_hom Q" and n=a, OF source bound fp fd fu])
   show ?thesis by (rule disjI2[OF alternative])
 next
   case False
   have ap: "0<a" using a_nonzero by arith
   have bp: "0<b" using False by arith
   show ?thesis
     by (rule preliminary_positive_singleton_diagonal_caseSplit[OF source pair degree member unique ap bp])
 qed
qed

lemma preliminary_diagonal_monomial_complete_caseSplit:
 fixes P Q::"complex poly_operator" and a b::nat and lam::complex
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and lam: "lam\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof -
 have scalar: "biv_monom lam 0 0=[:[:lam:]:]" by (simp only: biv_monom_def monom_0)
 have expansion: "biv_monom lam a b=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^b"
   using biv_monom_factor[where c=lam and i=a and j=b] by (simp only: scalar)
 have factor: "leading_form 1 1 P=biv_monom lam a b"
   by (rule trans[OF shape expansion[symmetric]])
 have support: "biv_support(leading_form 1 1 P)={(a,b)}"
   by (simp only: factor; simp add: weighted_support_monom lam)
 have member: "(a,b)\<in>biv_support(leading_form 1 1 P)" by (simp only: support; simp)
 have unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)" by (simp only: support; simp)
 have degree: "total_degree P=a+b" using diagonal_face_point_total_degree[OF member] by simp
 show ?thesis
   by (rule preliminary_singleton_diagonal_complete_caseSplit[OF source bound pair degree member unique])
qed

lemma preliminary_diagonal_single_factor_complete_caseSplit:
 fixes P Q::"complex poly_operator" and a k::nat and lam alpha::complex
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and k: "1\<le>k" and lam: "lam\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof (cases "alpha=0")
 case True
 have monomial: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*(biv_monom 1 0 1)^k"
   using shape True by simp
 show ?thesis
   by (rule preliminary_diagonal_monomial_complete_caseSplit[OF source bound pair lam monomial])
next
 case False show ?thesis
   by (rule preliminary_diagonal_x_factor_complete_caseSplit[OF source bound pair k lam False shape])
qed

lemma preliminary_universal_caseSplit:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof -
 have direction: "is_direction 1 1" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 1 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 let ?n="nat(v_degree 1 1 P)"
 have weight: "v_degree 1 1 P=int ?n" using positive by simp
 consider (constantcut) lam where "lam\<noteq>0" "cut_poly 1 1 P=[:lam:]"
   | (one) lam alpha k where "lam\<noteq>0" "1\<le>k" "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^k"
   | (two) lam alpha beta u v where "lam\<noteq>0" "alpha\<noteq>beta" "1\<le>u" "1\<le>v"
      "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
   using preliminary_diagonal_cut_factorization[OF source pair] by blast
 then show ?thesis
 proof cases
   case constantcut
   have face: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^?n*(biv_monom 1 0 1)^0"
     using diagonal_face_eq_of_constant_cut[OF weight constantcut(2)] by simp
   show ?thesis
     by (rule preliminary_diagonal_monomial_complete_caseSplit[OF source bound pair constantcut(1) face])
 next
   case one
   have cut_bound: "degree(cut_poly 1 1 P)\<le>?n" by (rule diagonal_cut_natDegree_le[OF weight])
   have degree: "degree(cut_poly 1 1 P)=k"
     by (simp add: one(3) degree_mult_eq degree_power_eq one(1))
   have kbound: "k\<le>?n" using cut_bound degree by simp
   have combined: "v_degree 1 1 P=int(?n-k+k+0)" using weight kbound by simp
   have cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^k*[:-0,1:]^0" using one(3) by simp
   have face: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^(?n-k)*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
     using diagonal_face_eq_of_factored_cut[OF combined cut] by simp
   show ?thesis
     by (rule preliminary_diagonal_single_factor_complete_caseSplit[OF source bound pair one(2) one(1) face])
 next
   case two
   have face: "leading_form 1 1 P=[:[:lam:]:]*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
     (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
     by (rule preliminary_two_root_cut_face[OF source pair two])
   show ?thesis
   proof (cases "alpha=0")
     case True
     have beta: "beta\<noteq>0" using two(2) True by auto
     have yshape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^u*
       (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v" using face True by simp
     have alternative: "case_alternative P"
       by (rule preliminary_diagonal_y_factor_complete_caseAlternative[
         where P=P and Q=Q and b=u and k=v and lam=lam and alpha=beta,
         OF source bound pair two(4) two(1) beta yshape])
     show ?thesis by (rule disjI1[OF alternative])
   next
     case False
     note alpha_nonzero = False
     show ?thesis
     proof (cases "beta=0")
       case True
       have yshape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^v*
         (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u"
         using face True by (simp add: mult.assoc mult.commute mult.left_commute)
       have alternative: "case_alternative P"
         by (rule preliminary_diagonal_y_factor_complete_caseAlternative[
           where P=P and Q=Q and b=v and k=u and lam=lam and alpha=alpha,
           OF source bound pair two(3) two(1) alpha_nonzero yshape])
       show ?thesis by (rule disjI1[OF alternative])
     next
       case False
       have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
       have linear: "poly_linear P" by (rule weyl_linear[OF carrier])
       have scalar_shape: "biv_monom c 0 0=[:[:c:]:]" for c::complex
         by (simp only: biv_monom_def monom_0)
       have linear_monom: "[:[:c:]:]*biv_monom 1 1 0=biv_monom c 1 0" for c::complex
         using biv_mult_monom[where c=c and a=0 and b=0 and d=1 and e=1 and f=0]
         by (simp only: scalar_shape mult_1_right add_0_left)
       have face_linear: "leading_form 1 1 P=[:[:lam:]:]*
         (biv_monom 1 0 1-biv_monom alpha 1 0)^u*
         (biv_monom 1 0 1-biv_monom beta 1 0)^v"
         using face by (simp only: linear_monom)
       have face_exact: "leading_form 1 1 P=biv_monom lam 0 0*
         (biv_monom 1 0 1-biv_monom alpha 1 0)^u*
         (biv_monom 1 0 1-biv_monom beta 1 0)^v"
         using face_linear by (simp only: scalar_shape[symmetric])
       have alternative: "two_root_total_symbol P"
       proof (unfold two_root_total_symbol_def, rule conjI[OF linear])
         show "\<exists>lam alpha beta u v. lam\<noteq>0 \<and> alpha\<noteq>0 \<and> beta\<noteq>0 \<and> alpha\<noteq>beta \<and> 1\<le>u \<and> 1\<le>v \<and>
           leading_form 1 1 P=biv_monom lam 0 0*(biv_monom 1 0 1-biv_monom alpha 1 0)^u*(biv_monom 1 0 1-biv_monom beta 1 0)^v"
           by (rule exI[where x=lam], rule exI[where x=alpha], rule exI[where x=beta],
               rule exI[where x=u], rule exI[where x=v])
              (intro conjI two(1) alpha_nonzero False two(2) two(3) two(4) face_exact)
       qed
       show ?thesis using linear alternative by (auto simp: case_alternative_def)
     qed
   qed
 qed
qed

lemma ggv_caseSplit_of_companion_degree_fields:
 assumes companion: "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
 (\<forall>rho sigma::int. is_direction rho sigma \<longrightarrow>
 (\<exists>mu::complex. \<exists>k::nat. \<exists>R F::complex bivariate. \<exists>m::int.
 mu\<noteq>0 \<and> 2\<le>k \<and> R\<noteq>0 \<and> weighted_homogeneous rho sigma m R \<and>
 weighted_homogeneous rho sigma (rho+sigma) F \<and>
 leading_form rho sigma P=[:[:mu:]:]*R^k \<and> biv_poisson R F=R))"
   and degree: "\<And>P Q::complex poly_operator. is_counterexample_pair P Q \<Longrightarrow>
     15<gcd(total_degree P)(total_degree Q)"
 shows "\<forall>P Q::complex poly_operator. is_counterexample_pair P Q \<longrightarrow>
   case_alternative P \<or> case_alternative(fourier_alg_hom P)"
proof (intro allI impI)
 fix P Q::"complex poly_operator" assume pair: "is_counterexample_pair P Q"
 have source: "GGVPreliminaryCompanionInput"
   by (rule preliminary_companion_of_power_companion_field[OF companion])
 have bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   by (rule uniform_degree_bound_of_degree_gcd[OF degree])
 show "case_alternative P \<or> case_alternative(fourier_alg_hom P)"
   by (rule preliminary_universal_caseSplit[OF source bound pair])
qed

end
