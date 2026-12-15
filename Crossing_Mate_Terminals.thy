theory Crossing_Mate_Terminals
  imports Bivariate_Multiplicity_Ratios Bivariate_Weighted_Symbols GGV_Companion_Theory
    Weyl_Symbol_Contractions Face_Slope_Geometry Companion_Endpoint_Geometry
begin

text \<open>Crossing and horizontal mate power descent, prime mate terminals, crossing face
endpoints, and horizontal corner exclusion.\<close>

section \<open>Crossing Base Mate Power\<close>

definition crossing_primitive_base::"complex\<Rightarrow>nat\<Rightarrow>nat\<Rightarrow>nat\<Rightarrow>complex bivariate" where
 "crossing_primitive_base alpha q rho s=
 ([:[:0,1:]:])*(1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q"

definition crossing_x_zero::"complex bivariate\<Rightarrow>complex poly" where
 "crossing_x_zero F=map_poly (\<lambda>f. poly f 0) F"

lemma crossing_x_zero_hom: "coefficient_hom crossing_x_zero"
 unfolding crossing_x_zero_def[abs_def]
 by (rule coefficient_hom_map_poly[OF coefficient_hom_poly_eval])
lemma crossing_x_zero_mult:
 "crossing_x_zero (F*G)=crossing_x_zero F*crossing_x_zero G"
 using crossing_x_zero_hom by (simp only: coefficient_hom_def; blast)
lemma crossing_x_zero_add:
 "crossing_x_zero (F+G)=crossing_x_zero F+crossing_x_zero G"
 using crossing_x_zero_hom by (simp only: coefficient_hom_def; blast)
lemma crossing_x_zero_power:
 "crossing_x_zero (F^n)=(crossing_x_zero F)^n"
 by (rule coefficient_hom_power[OF crossing_x_zero_hom])
lemma crossing_x_zero_one [simp]: "crossing_x_zero 1=1"
 using crossing_x_zero_hom by (simp only: coefficient_hom_def; blast)
lemma crossing_x_zero_zero [simp]: "crossing_x_zero 0=0"
 using crossing_x_zero_hom by (simp only: coefficient_hom_def; blast)
lemma crossing_x_zero_X [simp]: "crossing_x_zero [:[:0,1:]:]=0"
 by (simp add: crossing_x_zero_def map_poly_pCons)
lemma crossing_x_zero_Y [simp]: "crossing_x_zero ([:0,1:]::complex bivariate)=[:0,1:]"
 by (simp add: crossing_x_zero_def map_poly_pCons)
lemma crossing_x_zero_scalar [simp]: "crossing_x_zero [:[:c:]:]=[:c:]"
 by (simp add: crossing_x_zero_def map_poly_pCons)

lemma crossing_inner_X_prime:
 "prime_elem ([:[:0,1:]:]::complex bivariate)"
 by (rule lift_prime_elem_poly, rule prime_elem_linear_field_poly) simp

lemma crossing_base_inner_factor_x_zero:
 assumes s: "0<s"
 shows "crossing_x_zero ((1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q)=1"
 by (simp only: crossing_x_zero_power crossing_x_zero_add crossing_x_zero_mult
   crossing_x_zero_one crossing_x_zero_X crossing_x_zero_Y crossing_x_zero_scalar zero_power[OF s]; simp)

lemma crossing_base_inner_factor_nonzero:
 assumes s: "0<s"
 shows "((1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q::complex bivariate)\<noteq>0"
proof
 assume zero: "(1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q=0"
 have "crossing_x_zero ((1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q)=0"
   by (simp only: zero crossing_x_zero_zero)
 then show False by (simp only: crossing_base_inner_factor_x_zero[OF s]; simp)
qed

lemma crossing_base_inner_factor_not_X_dvd:
 assumes s: "0<s"
 shows "\<not>([:[:0,1:]:]::complex bivariate) dvd
   (1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q"
proof
 assume divisor: "([:[:0,1:]:]::complex bivariate) dvd
   (1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q"
 then obtain F where F: "(1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q=[:[:0,1:]:]*F"
   by (elim dvdE)
 have "crossing_x_zero ((1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^q)=0"
   by (simp only: F crossing_x_zero_mult crossing_x_zero_X mult_zero_left)
 then show False by (simp only: crossing_base_inner_factor_x_zero[OF s]; simp)
qed

lemma crossing_primitive_base_nonzero:
 assumes s: "0<s"
 shows "crossing_primitive_base alpha q rho s\<noteq>0"
 using crossing_base_inner_factor_nonzero[OF s, where alpha=alpha and q=q and rho=rho]
 by (simp add: crossing_primitive_base_def)

lemma crossing_primitive_base_X_multiplicity:
 assumes s: "0<s"
 shows "multiplicity ([:[:0,1:]:]::complex bivariate) (crossing_primitive_base alpha q rho s)=1"
proof -
 let ?X="[:[:0,1:]:]::complex bivariate"
 let ?H="(1+[:[:alpha:]:]*?X^s*([:0,1:])^rho)^q"
 have X: "?X\<noteq>0" by simp
 have H: "?H\<noteq>0" by (rule crossing_base_inner_factor_nonzero[OF s])
 have zero: "multiplicity ?X ?H=0"
   using prime_elem_multiplicity_eq_zero_iff[OF crossing_inner_X_prime H]
     crossing_base_inner_factor_not_X_dvd[OF s, where alpha=alpha and q=q and rho=rho] by blast
 show ?thesis by (simp only: crossing_primitive_base_def
   prime_elem_multiplicity_mult_distrib[OF crossing_inner_X_prime X H]
   multiplicity_prime[OF crossing_inner_X_prime] zero add_0)
qed

lemma crossingBase_power_ratio_exponent_divides:
 fixes B::"complex bivariate"
 assumes s: "0<s" and B: "B\<noteq>0"
 and power: "B^rho=[:[:c:]:]*(crossing_primitive_base alpha q rho s)^omega"
 shows "rho dvd omega"
proof -
 have c: "c\<noteq>0"
 proof
   assume "c=0"
   then have "B^rho=0" using power by simp
   then show False using B by simp
 qed
 have ratio: "rho*multiplicity ([:[:0,1:]:]::complex bivariate) B=
   omega*multiplicity ([:[:0,1:]:]::complex bivariate) (crossing_primitive_base alpha q rho s)"
   by (rule multiplicity_power_ratio[OF B crossing_primitive_base_nonzero[OF s] c power crossing_inner_X_prime])
 have product: "rho*multiplicity ([:[:0,1:]:]::complex bivariate) B=omega"
   using ratio by (simp only: crossing_primitive_base_X_multiplicity[OF s] mult_1_right)
 show ?thesis by (rule dvdI[of _ _ "multiplicity ([:[:0,1:]:]::complex bivariate) B"])
   (rule sym[OF product])
qed

lemma crossingBase_power_ratio_mate_power:
 fixes B::"complex bivariate"
 assumes s: "0<s" and rho: "0<rho" and omega: "0<omega" and B: "B\<noteq>0"
 and power: "B^rho=[:[:c:]:]*(crossing_primitive_base alpha q rho s)^omega"
 shows "\<exists>j::nat. \<exists>nu::complex. 0<j \<and> omega=rho*j \<and>
   B=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
proof -
 have divides: "rho dvd omega" by (rule crossingBase_power_ratio_exponent_divides[OF s B power])
 obtain j where j: "omega=rho*j" using divides by (elim dvdE)
 have positive: "0<j" using j omega by (cases j) auto
 have same_power: "B^rho=[:[:c:]:]*((crossing_primitive_base alpha q rho s)^j)^rho"
   using power by (simp only: j power_mult mult.commute)
 have base: "(crossing_primitive_base alpha q rho s)^j\<noteq>0"
   using crossing_primitive_base_nonzero[OF s, where alpha=alpha and q=q and rho=rho] by simp
 obtain nu where form: "B=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
   using equal_positive_powers_scalar_ratio[OF rho B base same_power] by blast
 show ?thesis by (rule exI[where x=j], rule exI[where x=nu], intro conjI)
   (rule positive j form)+
qed

lemma crossingBase_not_proper_power:
 fixes S::"complex bivariate"
 assumes s: "0<s" and nu: "nu\<noteq>0" and a: "a\<noteq>0" and k: "2\<le>k" and S: "S\<noteq>0"
 shows "[:[:nu:]:]*crossing_primitive_base alpha q rho s\<noteq>[:[:a:]:]*S^k"
proof
 let ?X="[:[:0,1:]:]::complex bivariate"
 let ?R="[:[:nu:]:]*crossing_primitive_base alpha q rho s"
 assume power: "?R=[:[:a:]:]*S^k"
 have scalar: "([:[:nu:]:]::complex bivariate)\<noteq>0" using nu by simp
 have base: "crossing_primitive_base alpha q rho s\<noteq>0"
   by (rule crossing_primitive_base_nonzero[OF s])
 have R: "?R\<noteq>0" using scalar base by simp
 have order: "multiplicity ?X ?R=1"
   by (simp only: prime_elem_multiplicity_mult_distrib[OF crossing_inner_X_prime scalar base]
     multiplicity_C_ne_zero[OF nu] crossing_primitive_base_X_multiplicity[OF s] add_0)
 have divides: "k dvd multiplicity ?X ?R"
   by (rule multiplicity_dvd_of_scalar_proper_power[OF R _ a power crossing_inner_X_prime])
      (use k in arith)
 have "k dvd 1" using divides by (simp only: order)
 then have "k\<le>1" by simp
 then show False using k by arith
qed

section \<open>Crossing Face Mate Power\<close>

lemma crossing_scalar_support:
 assumes mu: "mu\<noteq>0"
 shows "biv_support ([:[:mu:]:]*F)=biv_support F"
 using mu by (auto simp: biv_support_def biv_coeff_def)

lemma poisson_scalar_power_right:
 fixes B R::"complex bivariate"
 shows "biv_poisson B ([:[:mu:]:]*R^Suc k)=
   ([:[:mu:]:]* of_nat(Suc k)*R^k)*biv_poisson B R"
proof -
 have dx: "biv_dx ([:[:mu:]:]::complex bivariate)=0" by (simp add: biv_dx_def map_poly_pCons)
 have dy: "biv_dy ([:[:mu:]:]::complex bivariate)=0" by (simp add: biv_dy_def)
 show ?thesis
   by (simp only: biv_poisson_def biv_dx_mult biv_dy_mult biv_dx_power_Suc biv_dy_power_Suc
      dx dy mult_zero_left add_0 add_0_right right_diff_distrib mult.assoc mult.left_commute mult.commute)
qed

lemma crossingFace_mate_power_ratio_constant:
 fixes P Q::"complex poly_operator" and p q rho s omega::nat
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and mu: "mu\<noteq>0" and p: "2\<le>p" and s: "0<s" and sr: "s<rho" and omega: "0<omega"
 and exact: "op_comp Q P- op_comp P Q=id"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Qw: "v_degree (int rho) (-int s) Q=int omega"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 shows "\<exists>c::complex. (leading_form (int rho) (-int s) Q)^rho=
   [:[:c:]:]*(crossing_primitive_base alpha q rho s)^omega"
proof -
 let ?R="crossing_primitive_base alpha q rho s"
 let ?B="leading_form (int rho) (-int s) Q"
 have rho: "0<rho" using sr by arith
 have rhoZ: "0<int rho" using rho by simp
 have sum: "0<int rho+(-int s)" using sr by simp
 have ppos: "0<p" using p by arith
 have lower: "2*int rho\<le>int p*int rho"
   by (rule mult_right_mono) (use p rhoZ in auto)
 have target: "0<v_degree (int rho) (-int s) Q+v_degree (int rho) (-int s) P-(int rho+(-int s))"
   using lower rhoZ omega sr by (simp only: Pw Qw; arith)
 have zero: "biv_poisson ?B ([:[:mu:]:]*?R^p)=0"
   using leadingPoisson_eq_zero_of_exact_commutator[OF P Q sum exact target] by (simp only: Pf)
 obtain k where pk: "p=Suc k" using ppos by (cases p) auto
 have factor: "([:[:mu:]:]* of_nat(Suc k)*?R^k)*biv_poisson ?B ?R=0"
   using zero by (simp only: pk poisson_scalar_power_right)
 have R: "?R\<noteq>0" by (rule crossing_primitive_base_nonzero[OF s])
 have complex_cast: "(of_nat(Suc k)::complex)\<noteq>0"
   by (simp only: of_nat_eq_0_iff; simp)
 have scalar: "([:[:mu:]:]* of_nat(Suc k)*?R^k::complex bivariate)\<noteq>0"
   using mu R complex_cast
     by (simp only: mult_eq_0_iff power_eq_0_iff of_nat_poly pCons_eq_0_iff; blast)
 have bracket: "biv_poisson ?B ?R=0" using factor scalar by (simp only: mult_eq_0_iff; blast)
 have Praw:
   "weighted_homogeneous (int rho) (-int s) (v_degree (int rho) (-int s) P) (leading_form (int rho) (-int s) P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have Phom: "weighted_homogeneous (int rho) (-int s) (int p*int rho) ([:[:mu:]:]*?R^p)"
   using Praw by (simp only: Pw Pf)
 have powerhom: "weighted_homogeneous (int rho) (-int s) (int p*int rho) (?R^p)"
   using Phom by (simp only: weighted_homogeneous_def crossing_scalar_support[OF mu])
 obtain m where hom: "weighted_homogeneous (int rho) (-int s) m ?R"
   and degree: "int p*int rho=int p*m"
   using weighted_homogeneous_root_of_power[OF R ppos powerhom] by blast
 have m: "m=int rho" using degree ppos by simp
 have Rhom: "weighted_homogeneous (int rho) (-int s) (int rho) ?R"
   using hom by (simp only: m)
 have Qraw: "weighted_homogeneous (int rho) (-int s) (v_degree (int rho) (-int s) Q) ?B"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have Bhom: "weighted_homogeneous (int rho) (-int s) (int omega) ?B"
   using Qraw by (simp only: Qw)
 have B: "?B\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use omega in \<open>simp add: Qw\<close>)
 show ?thesis using homogeneous_poisson_power_ratio[OF rho omega B R Bhom Rhom bracket] by blast
qed

lemma crossingFace_mate_exponent_divides:
 fixes P Q::"complex poly_operator" and p q rho s omega::nat
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and mu: "mu\<noteq>0" and p: "2\<le>p" and s: "0<s" and sr: "s<rho" and omega: "0<omega"
 and exact: "op_comp Q P- op_comp P Q=id"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Qw: "v_degree (int rho) (-int s) Q=int omega"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 shows "rho dvd omega"
proof -
 have B: "leading_form (int rho) (-int s) Q\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use omega in \<open>simp add: Qw\<close>)
 obtain c where power: "(leading_form (int rho) (-int s) Q)^rho=
   [:[:c:]:]*(crossing_primitive_base alpha q rho s)^omega"
   using crossingFace_mate_power_ratio_constant[OF P Q mu p s sr omega exact Pw Qw Pf] by blast
 show ?thesis by (rule crossingBase_power_ratio_exponent_divides[OF s B power])
qed

lemma crossingFace_mate_is_base_power:
 fixes P Q::"complex poly_operator" and p q rho s omega::nat
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and mu: "mu\<noteq>0" and p: "2\<le>p" and s: "0<s" and sr: "s<rho" and omega: "0<omega"
 and exact: "op_comp Q P- op_comp P Q=id"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Qw: "v_degree (int rho) (-int s) Q=int omega"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 shows "\<exists>j::nat. \<exists>nu::complex. 0<j \<and> nu\<noteq>0 \<and> omega=rho*j \<and>
   leading_form (int rho) (-int s) Q=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
proof -
 let ?B="leading_form (int rho) (-int s) Q"
 have B: "?B\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree) (use omega in \<open>simp add: Qw\<close>)
 obtain c where power: "?B^rho=[:[:c:]:]*(crossing_primitive_base alpha q rho s)^omega"
   using crossingFace_mate_power_ratio_constant[OF P Q mu p s sr omega exact Pw Qw Pf] by blast
 have rho: "0<rho" using sr by arith
 obtain j nu where j: "0<j" and weight: "omega=rho*j"
 and form: "?B=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
   using crossingBase_power_ratio_mate_power[OF s rho omega B power] by blast
 have nu: "nu\<noteq>0" using form B by auto
 show ?thesis by (rule exI[where x=j], rule exI[where x=nu], intro conjI)
   (rule j nu weight form)+
qed

section \<open>Crossing Mate Descent Terminal\<close>

lemma vDeg_pos_of_positive_grade:
 fixes T::"complex poly_operator" and rho s::nat
 assumes T: "T\<in>weyl_algebra" and sr: "s<rho"
 and grade: "\<exists>e\<in>biv_support(pbw_symbol T). 0<pair_grade e"
 shows "0<v_degree (int rho) (-int s) T"
proof -
 obtain e where e: "e\<in>biv_support(pbw_symbol T)" and g: "0<pair_grade e" using grade by blast
 have rho: "0<int rho" using sr by (simp; arith)
 have sum: "0<int rho+(-int s)" using sr by simp
 have lower: "int rho\<le>pair_weight (int rho) (-int s) e"
   by (rule positive_grade_weight_ge_rho[OF rho sum g])
 show ?thesis using lower symbol_weight_le_v_degree[OF e, of "int rho" "-int s"] rho by arith
qed

lemma counterexample_mate_weight_pos:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes H: "GGVInputs" and pair: "is_counterexample_pair P Q" and sr: "s<rho"
 shows "0<v_degree (int rho) (-int s) Q"
proof -
 have swap: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 have Q: "Q\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have grades: "GGVGradesInput" by (rule GGVInputs_grades_opposite[OF H])
 have grade: "\<exists>e\<in>biv_support(pbw_symbol Q). 0<pair_grade e"
   using grades swap unfolding GGVGradesInput_def by blast
 show ?thesis by (rule vDeg_pos_of_positive_grade[OF Q sr grade])
qed

lemma weightedDegree_eq_coe_of_vDeg_pos:
 fixes T::"complex poly_operator"
 assumes T: "T\<in>weyl_algebra" and positive: "0<v_degree rho sigma T"
 shows "weighted_degree rho sigma (pbw_symbol T)=bot.Value(v_degree rho sigma T)"
 using positive by (cases "weighted_degree rho sigma (pbw_symbol T)"; simp_all add: v_degree_def)

lemma crossing_scalar_power:
 "([:[:mu:]:]::complex bivariate)^n=[:[:mu^n:]:]"
 by (induction n; simp_all add: one_pCons)

text \<open>Least positive mate weight is the native well-order presentation
of the source strong-induction descent. The subtraction and strict drop
are the checked source producers; all intermediate mates remain unrestricted.\<close>

lemma crossingFace_mate_descent_terminal:
 fixes P Q::"complex poly_operator" and p q rho s::nat
 assumes H: "GGVInputs" and mu: "mu\<noteq>0" and p: "2\<le>p" and s: "0<s" and sr: "s<rho"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 and pair: "is_counterexample_pair P Q"
 shows "\<exists>Q'::complex poly_operator. \<exists>j::nat. \<exists>nu::complex.
 is_counterexample_pair P Q' \<and> 0<j \<and> \<not>p dvd j \<and> nu\<noteq>0 \<and>
 v_degree (int rho) (-int s) Q'=int(rho*j) \<and>
 leading_form (int rho) (-int s) Q'=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
proof -
 let ?v="\<lambda>T::complex poly_operator. v_degree (int rho) (-int s) T"
 let ?property="\<lambda>N::nat. \<exists>T::complex poly_operator. is_counterexample_pair P T \<and> nat(?v T)=N"
 let ?N="Least ?property"
 have exists: "\<exists>N. ?property N" using pair by blast
 have chosen: "?property ?N" by (rule LeastI_ex[OF exists])
 obtain T where Tpair: "is_counterexample_pair P T" and measure: "nat(?v T)=?N"
   using chosen by blast
 have minimal: "?N\<le>nat(?v U)" if U: "is_counterexample_pair P U" for U
   by (rule Least_le) (use U in blast)
 have P: "P\<in>weyl_algebra" and T: "T\<in>weyl_algebra" and exact: "op_comp T P- op_comp P T=id"
   using Tpair by (auto simp: is_counterexample_pair_def)
 have Tpos: "0<?v T" by (rule counterexample_mate_weight_pos[OF H Tpair sr])
 have Tweight: "?v T=int ?N" using Tpos measure by simp
 have Npos: "0<?N" using measure Tpos by simp
 obtain j nu where j: "0<j" and nu: "nu\<noteq>0" and Nj: "?N=rho*j"
 and Tf: "leading_form (int rho) (-int s) T=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
   using crossingFace_mate_is_base_power[OF P T mu p s sr Npos exact Pw Tweight Pf] by blast
 have not_divides: "\<not>p dvd j"
 proof
   assume divides: "p dvd j"
   obtain k where jk: "j=p*k" using divides by (elim dvdE)
   have kpos: "0<k" using j jk by (cases k) auto
   obtain a where k: "k=Suc a" using kpos by (cases k) auto
   let ?c="nu/(mu^Suc a)"
   let ?T'="T-(\<lambda>f. smult ?c ((P ^^ Suc a) f))"
   have c: "?c\<noteq>0" using nu mu by simp
   have mate_after: "is_counterexample_pair P ?T'"
     by (rule isCounterexamplePair_mateSubtraction[OF Tpair])
   have nextpos: "0<?v ?T'" by (rule counterexample_mate_weight_pos[OF H mate_after sr])
   have rho: "0<int rho" using sr by (simp; arith)
   have sum: "0<int rho+(-int s)" using sr by simp
   have ppos: "0<int p" using p by (simp; arith)
   have Ppos: "0<?v P" using rho ppos by (simp only: Pw; simp)
   have Pdegree: "weighted_degree (int rho) (-int s) (pbw_symbol P)=bot.Value(int p*int rho)"
     using weightedDegree_eq_coe_of_vDeg_pos[OF P Ppos] by (simp only: Pw)
   have weight: "?v T=int(Suc a)*(int p*int rho)"
     by (simp only: Tweight Nj jk k; simp add: algebra_simps)
   have positive: "0<int(Suc a)*(int p*int rho)" using Tpos by (simp only: weight)
   have Tdegree:
     "weighted_degree (int rho) (-int s) (pbw_symbol T)=bot.Value(int(Suc a)*(int p*int rho))"
     using weightedDegree_eq_coe_of_vDeg_pos[OF T Tpos] by (simp only: weight)
   have face: "leading_form (int rho) (-int s) T=
     smult [:?c:] ((leading_form (int rho) (-int s) P)^Suc a)"
   proof -
     have power: "((leading_form (int rho) (-int s) P)^Suc a)=
       [:[:mu^Suc a:]:]*(crossing_primitive_base alpha q rho s)^j"
       by (simp only: Pf power_mult_distrib crossing_scalar_power power_mult[symmetric] jk k)
     show ?thesis by (simp only: power Tf; simp add: mu)
   qed
   have drop: "?v ?T'<int(Suc a)*(int p*int rho)"
     by (rule mateSubtraction_weight_drop_of_power_face[OF P T c sum positive Pdegree Tdegree face])
   have strict: "?v ?T'<int ?N" using drop by (simp only: weight[symmetric] Tweight)
   have decrease: "nat(?v ?T')<?N" using strict nextpos Npos by simp
   show False using minimal[OF mate_after] decrease by arith
 qed
 have finalweight: "?v T=int(rho*j)" by (simp only: Tweight Nj)
 show ?thesis
   by (rule exI[where x=T], rule exI[where x=j], rule exI[where x=nu], intro conjI)
      (rule Tpair j not_divides nu finalweight Tf)+
qed

section \<open>Prime Mate Terminal\<close>

lemma crossingFace_mate_exponent_ne_one:
 fixes P Q::"complex poly_operator" and q rho s j::nat
 assumes H: "GGVInputs" and s: "0<s" and nu: "nu\<noteq>0"
 and direction: "is_direction (int rho) (-int s)"
 and pair: "is_counterexample_pair P Q"
 and Qf: "leading_form (int rho) (-int s) Q=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
 shows "j\<noteq>1"
proof
 assume one: "j=1"
 have swap: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 have companion: "GGVCompanionInput" by (rule GGVInputs_companion[OF H])
 obtain a k S F m where a: "a\<noteq>0" and k: "2\<le>k" and S: "S\<noteq>0"
 and face: "leading_form (int rho) (-int s) Q=[:[:a:]:]*S^k"
   using companion swap direction unfolding GGVCompanionInput_def by blast
 have equality: "[:[:nu:]:]*crossing_primitive_base alpha q rho s=[:[:a:]:]*S^k"
   using face by (simp only: Qf one power_one_right)
 show False using crossingBase_not_proper_power[OF s nu a k S] equality by contradiction
qed

lemma crossingFace_prime_terminal:
 fixes P Q::"complex poly_operator" and p q rho s::nat
 assumes H: "GGVInputs" and mu: "mu\<noteq>0" and p: "prime p"
 and s: "0<s" and sr: "s<rho" and direction: "is_direction (int rho) (-int s)"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 and pair: "is_counterexample_pair P Q"
 shows "\<exists>Q'::complex poly_operator. \<exists>j::nat. \<exists>nu::complex.
 is_counterexample_pair P Q' \<and>1<j \<and>coprime j p \<and>nu\<noteq>0 \<and>
 v_degree (int rho) (-int s) Q'=int(rho*j) \<and>
 leading_form (int rho) (-int s) Q'=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
proof -
 have p2: "2\<le>p" by (rule prime_ge_2_nat[OF p])
 obtain Q' j nu where pair': "is_counterexample_pair P Q'" and j: "0<j"
 and notdividing: "\<not>p dvd j" and nu: "nu\<noteq>0"
 and weight: "v_degree (int rho) (-int s) Q'=int(rho*j)"
 and face: "leading_form (int rho) (-int s) Q'=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
   using crossingFace_mate_descent_terminal[OF H mu p2 s sr Pw Pf pair] by blast
 have notone: "j\<noteq>1" by (rule crossingFace_mate_exponent_ne_one[OF H s nu direction pair' face])
 have greater: "1<j" using j notone by arith
 have coprime: "coprime j p" by (rule primeMateExponent_coprime[OF p notdividing])
 show ?thesis by (rule exI[where x=Q'], rule exI[where x=j], rule exI[where x=nu], intro conjI)
   (rule pair' greater coprime nu weight face)+
qed

lemma primeMate_terminal_signed_ratio:
 fixes P Q::"complex poly_operator" and p j rho s::nat
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and p: "prime p" and j: "1<j" and rho: "0<rho" and cop: "coprime j p"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Qw: "v_degree (int rho) (-int s) Q=int(rho*j)"
 shows "\<not>v_degree (int rho) (-int s) P dvd v_degree (int rho) (-int s) Q \<and>
 \<not>v_degree (int rho) (-int s) Q dvd v_degree (int rho) (-int s) P \<and>
 v_degree (int rho) (-int s) Q*int p=v_degree (int rho) (-int s) P*int j \<and>
 (of_int(v_degree (int rho) (-int s) Q)::rat)/ of_int(v_degree (int rho) (-int s) P)= of_nat j/ of_nat p"
proof -
 have notdividing: "\<not>p dvd j"
 proof
   assume divides: "p dvd j"
   have unit: "p=1" by (rule coprime_common_divisor_nat[OF cop divides]) simp
   show False using unit prime_gt_1_nat[OF p] by arith
 qed
 have signed: "\<not>int p*int rho dvd int j*int rho \<and>\<not>int j*int rho dvd int p*int rho"
   by (rule primeMateWeights_nonintegral_int[OF p j rho notdividing])
 have Qdegree: "v_degree (int rho) (-int s) Q=int j*int rho"
   by (simp only: Qw of_nat_mult mult.commute)
 have forward: "\<not>v_degree (int rho) (-int s) P dvd v_degree (int rho) (-int s) Q"
   unfolding Pw Qdegree by (rule conjunct1[OF signed])
 have backward: "\<not>v_degree (int rho) (-int s) Q dvd v_degree (int rho) (-int s) P"
   unfolding Pw Qdegree by (rule conjunct2[OF signed])
 have cross: "v_degree (int rho) (-int s) Q*int p=v_degree (int rho) (-int s) P*int j"
   by (simp only: Pw Qw of_nat_mult; simp add: algebra_simps)
 have ratio:
   "(of_int(v_degree (int rho) (-int s) Q)::rat)/ of_int(v_degree (int rho) (-int s) P)= of_nat j/ of_nat p"
   using primeMateWeight_ratio[where j=j, OF p rho]
   by (simp only: Pw Qw of_int_mult of_int_of_nat_eq of_nat_mult mult.commute)
 show ?thesis by (intro conjI) (rule forward backward cross ratio)+
qed

section \<open>Horizontal Mate Power\<close>

lemma weight_of_mem_leadingForm:
 fixes T::"complex poly_operator"
 assumes T: "T\<in>weyl_algebra" and member: "e\<in>biv_support(leading_form rho sigma T)"
 shows "pair_weight rho sigma e=v_degree rho sigma T"
 using member by (auto simp: leading_form_def weighted_component_support)

lemma horizontalFace_weight:
 fixes T::"complex poly_operator"
 assumes T: "T\<in>weyl_algebra" and nu: "nu\<noteq>0"
 and face: "leading_form 1 0 T=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^e"
 shows "v_degree 1 0 T=int e"
proof -
 have base_zero: "poly (crossing_primitive_base alpha 2 1 0) 0=([:0,1:]::complex poly)"
   by (simp only: crossing_primitive_base_def power_0 power_one_right poly_mult poly_add poly_power
       poly_pCons poly_0 poly_1; simp)
 have scalar_zero: "poly ([:[:nu:]:]::complex bivariate) 0=[:nu:]" by simp
 have evaluation: "poly (leading_form 1 0 T) 0=[:nu:]*([:0,1:]::complex poly)^e"
   using arg_cong[OF face, of "\<lambda>F::complex bivariate. poly F 0"]
   by (simp only: poly_mult poly_power scalar_zero base_zero)
 have evaluated: "coeff (leading_form 1 0 T) 0=[:nu:]*([:0,1:]::complex poly)^e"
   using evaluation by (simp only: poly_0_coeff_0)
 have Xpower: "([:0,1:]::complex poly)^e=monom 1 e" by (simp add: monom_altdef)
 have coefficient: "biv_coeff(leading_form 1 0 T) e 0=nu"
   by (simp add: biv_coeff_def evaluated Xpower)
 have member: "(e,0)\<in>biv_support(leading_form 1 0 T)"
   using coefficient nu by (simp add: biv_support_def)
 have "pair_weight 1 0 (e,0)=v_degree 1 0 T" by (rule weight_of_mem_leadingForm[OF T member])
 then show ?thesis by (simp add: pair_weight_def)
qed

lemma horizontal_base_inner_factor_x_zero:
 "crossing_x_zero ((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)=
   (1+[:alpha:]*([:0,1:]::complex poly))^2"
 by (simp only: crossing_x_zero_power crossing_x_zero_add crossing_x_zero_mult
   crossing_x_zero_one crossing_x_zero_scalar crossing_x_zero_Y)

lemma horizontal_base_inner_factor_at_zero:
 "poly(crossing_x_zero ((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)) 0=1"
 by (simp only: horizontal_base_inner_factor_x_zero poly_power poly_add poly_mult; simp)

lemma horizontal_base_inner_factor_nonzero:
 "((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)\<noteq>0"
proof
 assume zero: "((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)=0"
 have evaluated: "poly(crossing_x_zero ((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)) 0=0"
   by (simp only: zero crossing_x_zero_zero) simp
 show False using evaluated by (simp only: horizontal_base_inner_factor_at_zero; simp)
qed

lemma horizontal_base_inner_factor_not_X_dvd:
 "\<not>([:[:0,1:]:]::complex bivariate) dvd (1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2"
proof
 assume divides: "([:[:0,1:]:]::complex bivariate) dvd (1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2"
 obtain F where form: "(1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2=[:[:0,1:]:]*F"
   using divides by (elim dvdE)
 have zero: "crossing_x_zero ((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)=0"
   by (simp only: form crossing_x_zero_mult crossing_x_zero_X mult_zero_left)
 have evaluated: "poly(crossing_x_zero ((1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2)) 0=0"
   by (simp only: zero) simp
 show False using evaluated by (simp only: horizontal_base_inner_factor_at_zero; simp)
qed

lemma horizontal_base_nonzero:
 "crossing_primitive_base alpha 2 1 0\<noteq>0"
 using horizontal_base_inner_factor_nonzero[where alpha=alpha]
 by (simp add: crossing_primitive_base_def)

lemma horizontal_base_X_multiplicity:
 "multiplicity ([:[:0,1:]:]::complex bivariate) (crossing_primitive_base alpha 2 1 0)=1"
proof -
 let ?X="[:[:0,1:]:]::complex bivariate"
 let ?H="(1+[:[:alpha:]:]*([:0,1:]::complex bivariate))^2"
 have X: "?X\<noteq>0" by simp
 have H: "?H\<noteq>0" by (rule horizontal_base_inner_factor_nonzero)
 have zero: "multiplicity ?X ?H=0"
   using prime_elem_multiplicity_eq_zero_iff[OF crossing_inner_X_prime H]
     horizontal_base_inner_factor_not_X_dvd[where alpha=alpha] by blast
 have form: "crossing_primitive_base alpha 2 1 0=?X*?H" by (simp add: crossing_primitive_base_def)
 show ?thesis
   by (simp only: form prime_elem_multiplicity_mult_distrib[OF crossing_inner_X_prime X H]
   multiplicity_prime[OF crossing_inner_X_prime] zero add_0)
qed

lemma horizontalBase_not_proper_power:
 fixes S::"complex bivariate"
 assumes nu: "nu\<noteq>0" and a: "a\<noteq>0" and k: "2\<le>k" and S: "S\<noteq>0"
 shows "[:[:nu:]:]*crossing_primitive_base alpha 2 1 0\<noteq>[:[:a:]:]*S^k"
proof
 let ?X="[:[:0,1:]:]::complex bivariate"
 let ?R="[:[:nu:]:]*crossing_primitive_base alpha 2 1 0"
 assume power: "?R=[:[:a:]:]*S^k"
 have scalar: "([:[:nu:]:]::complex bivariate)\<noteq>0" using nu by simp
 have base: "crossing_primitive_base alpha 2 1 0\<noteq>0" by (rule horizontal_base_nonzero)
 have R: "?R\<noteq>0" using scalar base by simp
 have order: "multiplicity ?X ?R=1"
   by (simp only: prime_elem_multiplicity_mult_distrib[OF crossing_inner_X_prime scalar base]
     multiplicity_C_ne_zero[OF nu] horizontal_base_X_multiplicity add_0)
 have divides: "k dvd multiplicity ?X ?R"
   by (rule multiplicity_dvd_of_scalar_proper_power[OF R _ a power crossing_inner_X_prime])
      (use k in arith)
 have "k dvd 1" using divides by (simp only: order)
 then have "k\<le>1" by simp
 then show False using k by arith
qed

lemma horizontal_mate_is_base_power:
 fixes P Q::"complex poly_operator" and p::nat
 assumes H: "GGVInputs" and mu: "mu\<noteq>0" and p: "2\<le>p"
 and Pf: "leading_form 1 0 P=[:[:mu:]:]*(crossing_primitive_base alpha 2 1 0)^p"
 and pair: "is_counterexample_pair P Q"
 shows "\<exists>j::nat. \<exists>nu::complex. 0<j \<and>nu\<noteq>0 \<and>v_degree 1 0 Q=int j \<and>
 leading_form 1 0 Q=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
proof -
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have Pw: "v_degree 1 0 P=int p" by (rule horizontalFace_weight[OF P mu Pf])
 have direction: "is_direction (1::int) 0" by (simp add: is_direction_def)
 obtain m j c where m: "0<m" and j: "0<j" and c: "c\<noteq>0"
 and mw: "int m=v_degree 1 0 P" and jw: "int j=v_degree 1 0 Q"
 and power: "(leading_form 1 0 Q)^m=[:[:c:]:]*(leading_form 1 0 P)^j"
   using counterexample_leading_faces_power_ratio[OF pair direction] by blast
 have mp: "m=p" using mw by (simp only: Pw of_nat_eq_iff)
 let ?R="crossing_primitive_base alpha 2 1 0"
 have relation: "(leading_form 1 0 Q)^p=[:[:c*mu^j:]:]*(?R^j)^p"
   using power
     by (simp only: mp Pf power_mult_distrib crossing_scalar_power power_mult[symmetric];
         simp add: mult.commute)
 have Qpos: "0<v_degree 1 0 Q" using j jw by simp
 have Qnz: "leading_form 1 0 Q\<noteq>0" by (rule global_leading_form_nonzero_of_positive_degree[OF Qpos])
 have Rnz: "?R^j\<noteq>0" using horizontal_base_nonzero[where alpha=alpha] by simp
 have ppos: "0<p" using p by arith
 obtain nu where face: "leading_form 1 0 Q=[:[:nu:]:]*?R^j"
   using equal_positive_powers_scalar_ratio[OF ppos Qnz Rnz relation] by blast
 have nu: "nu\<noteq>0" using face Qnz by auto
 have weight: "v_degree 1 0 Q=int j" by (rule sym[OF jw])
 show ?thesis by (rule exI[where x=j], rule exI[where x=nu], intro conjI)
   (rule j nu weight face)+
qed

section \<open>Horizontal Mate Descent\<close>

lemma horizontal_counterexample_mate_weight_pos:
 fixes P Q::"complex poly_operator"
 assumes H: "GGVInputs" and pair: "is_counterexample_pair P Q"
 shows "0<v_degree 1 0 Q"
 using counterexample_mate_weight_pos[where rho=1 and s=0, OF H pair]
 by simp

lemma horizontal_mate_descent_terminal:
 fixes P Q::"complex poly_operator" and p::nat
 assumes H: "GGVInputs" and mu: "mu\<noteq>0" and p: "2\<le>p"
 and Pw: "v_degree 1 0 P=int p"
 and Pf: "leading_form 1 0 P=[:[:mu:]:]*(crossing_primitive_base alpha 2 1 0)^p"
 and pair: "is_counterexample_pair P Q"
 shows "\<exists>Q'::complex poly_operator. \<exists>j::nat. \<exists>nu::complex.
 is_counterexample_pair P Q' \<and>0<j \<and>\<not>p dvd j \<and>nu\<noteq>0 \<and>
 v_degree 1 0 Q'=int j \<and>
 leading_form 1 0 Q'=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
proof -
 let ?v="\<lambda>T::complex poly_operator. v_degree (1) 0 T"
 let ?property="\<lambda>N::nat. \<exists>T::complex poly_operator. is_counterexample_pair P T \<and> nat(?v T)=N"
 let ?N="Least ?property"
 have exists: "\<exists>N. ?property N" using pair by blast
 have chosen: "?property ?N" by (rule LeastI_ex[OF exists])
 obtain T where Tpair: "is_counterexample_pair P T" and measure: "nat(?v T)=?N"
   using chosen by blast
 have minimal: "?N\<le>nat(?v U)" if U: "is_counterexample_pair P U" for U
   by (rule Least_le) (use U in blast)
 have P: "P\<in>weyl_algebra" and T: "T\<in>weyl_algebra" and exact: "op_comp T P- op_comp P T=id"
   using Tpair by (auto simp: is_counterexample_pair_def)
 have Tpos: "0<?v T" by (rule horizontal_counterexample_mate_weight_pos[OF H Tpair])
 have Tweight: "?v T=int ?N" using Tpos measure by simp
 have Npos: "0<?N" using measure Tpos by simp
 obtain j nu where j: "0<j" and nu: "nu\<noteq>0"
 and jw: "?v T=int j"
 and Tf: "leading_form 1 0 T=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
   using horizontal_mate_is_base_power[OF H mu p Pf Tpair] by blast
 have Nj: "?N=j" using Tweight jw by simp
 have not_divides: "\<not>p dvd j"
 proof
   assume divides: "p dvd j"
   obtain k where jk: "j=p*k" using divides by (elim dvdE)
   have kpos: "0<k" using j jk by (cases k) auto
   obtain a where k: "k=Suc a" using kpos by (cases k) auto
   let ?c="nu/(mu^Suc a)"
   let ?T'="T-(\<lambda>f. smult ?c ((P ^^ Suc a) f))"
   have c: "?c\<noteq>0" using nu mu by simp
   have mate_after: "is_counterexample_pair P ?T'"
     by (rule isCounterexamplePair_mateSubtraction[OF Tpair])
   have nextpos: "0<?v ?T'" by (rule horizontal_counterexample_mate_weight_pos[OF H mate_after])
   have rho: "(0::int)<1" by simp
   have sum: "(0::int)<1+0" by simp
   have ppos: "0<int p" using p by (simp; arith)
   have Ppos: "0<?v P" using rho ppos by (simp add: Pw)
   have Pdegree: "weighted_degree (1) 0 (pbw_symbol P)=bot.Value(int p*1)"
     using weightedDegree_eq_coe_of_vDeg_pos[OF P Ppos] by (simp add: Pw)
   have weight: "?v T=int(Suc a)*(int p*1)"
     by (simp only: Tweight Nj jk k; simp add: algebra_simps)
   have positive: "0<int(Suc a)*(int p*1)" using Tpos by (simp only: weight)
   have Tdegree: "weighted_degree (1) 0 (pbw_symbol T)=bot.Value(int(Suc a)*(int p*1))"
     using weightedDegree_eq_coe_of_vDeg_pos[OF T Tpos] by (simp only: weight)
   have face: "leading_form (1) 0 T=
     smult [:?c:] ((leading_form (1) 0 P)^Suc a)"
   proof -
     have power: "((leading_form (1) 0 P)^Suc a)=
       [:[:mu^Suc a:]:]*(crossing_primitive_base alpha 2 1 0)^j"
       by (simp only: Pf power_mult_distrib crossing_scalar_power power_mult[symmetric] jk k)
     show ?thesis by (simp only: power Tf; simp add: mu)
   qed
   have drop: "?v ?T'<int(Suc a)*(int p*1)"
     by (rule mateSubtraction_weight_drop_of_power_face[OF P T c sum positive Pdegree Tdegree face])
   have strict: "?v ?T'<int ?N" using drop by (simp only: weight[symmetric] Tweight)
   have decrease: "nat(?v ?T')<?N" using strict nextpos Npos by simp
   show False using minimal[OF mate_after] decrease by arith
 qed
 have finalweight: "?v T=int(j)" by (simp only: Tweight Nj)
 show ?thesis
   by (rule exI[where x=T], rule exI[where x=j], rule exI[where x=nu], intro conjI)
      (rule Tpair j not_divides nu finalweight Tf)+
qed

section \<open>Horizontal Prime Terminal\<close>

lemma horizontal_mate_exponent_ne_one:
 fixes P Q::"complex poly_operator" and j::nat
 assumes H: "GGVInputs" and nu: "nu\<noteq>0" and direction: "is_direction 1 0"
 and pair: "is_counterexample_pair P Q"
 and Qf: "leading_form 1 0 Q=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
 shows "j\<noteq>1"
proof
 assume one: "j=1"
 have swap: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 have companion: "GGVCompanionInput" by (rule GGVInputs_companion[OF H])
 obtain a k S F m where a: "a\<noteq>0" and k: "2\<le>k" and S: "S\<noteq>0"
 and face: "leading_form 1 0 Q=[:[:a:]:]*S^k"
   using companion swap direction unfolding GGVCompanionInput_def by blast
 have equality: "[:[:nu:]:]*crossing_primitive_base alpha 2 1 0=[:[:a:]:]*S^k"
   using face by (simp only: Qf one power_one_right)
 show False using horizontalBase_not_proper_power[OF nu a k S] equality by contradiction
qed

lemma horizontal_prime_terminal:
 fixes P Q::"complex poly_operator" and p::nat
 assumes H: "GGVInputs" and mu: "mu\<noteq>0" and p: "prime p"
 and Pf: "leading_form 1 0 P=[:[:mu:]:]*(crossing_primitive_base alpha 2 1 0)^p"
 and pair: "is_counterexample_pair P Q"
 shows "\<exists>Q'::complex poly_operator. \<exists>j::nat. \<exists>nu::complex.
 is_counterexample_pair P Q' \<and>1<j \<and>coprime j p \<and>nu\<noteq>0 \<and>
 v_degree 1 0 Q'=int j \<and>
 leading_form 1 0 Q'=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
proof -
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have Pw: "v_degree 1 0 P=int p" by (rule horizontalFace_weight[OF P mu Pf])
 have p2: "2\<le>p" by (rule prime_ge_2_nat[OF p])
 obtain Q' j nu where pair': "is_counterexample_pair P Q'" and j: "0<j"
 and notdividing: "\<not>p dvd j" and nu: "nu\<noteq>0"
 and weight: "v_degree 1 0 Q'=int j"
 and face: "leading_form 1 0 Q'=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
   using horizontal_mate_descent_terminal[OF H mu p2 Pw Pf pair] by blast
 have direction: "is_direction (1::int) 0" by (simp add: is_direction_def)
 have notone: "j\<noteq>1" by (rule horizontal_mate_exponent_ne_one[OF H nu direction pair' face])
 have greater: "1<j" using j notone by arith
 have coprime: "coprime j p" by (rule primeMateExponent_coprime[OF p notdividing])
 show ?thesis by (rule exI[where x=Q'], rule exI[where x=j], rule exI[where x=nu], intro conjI)
   (rule pair' greater coprime nu weight face)+
qed

section \<open>Crossing Face Endpoints\<close>

lemma crossing_biv_coeff_one [simp]:
 "biv_coeff (1::'a::field bivariate) i j=(if i=0 \<and> j=0 then 1 else 0)"
 by (simp add: biv_coeff_def coeff_1 split: if_splits)

lemma crossing_biv_coeff_monom_left_mult:
 "biv_coeff (biv_monom c e 0*H) (e+i) j=c*biv_coeff H i j"
 by (simp add: biv_coeff_def biv_monom_def coeff_monom_mult smult_monom)

lemma crossing_primitive_base_binomial_form:
 "crossing_primitive_base alpha q rho s=biv_monom 1 1 0*(1+biv_monom alpha s rho)^q"
proof -
 have X: "([:[:0,1:]:]::complex bivariate)=biv_monom 1 1 0"
   by (simp add: biv_monom_def monom_0 monom_altdef)
 have Y: "([:0,1:]::complex bivariate)=biv_monom 1 0 1"
   by (simp add: biv_monom_def monom_0 monom_altdef one_pCons)
 have scalar: "([:[:alpha:]:]::complex bivariate)=biv_monom alpha 0 0"
   by (simp add: biv_monom_def monom_0)
 show ?thesis
   by (simp only: crossing_primitive_base_def X Y scalar corner_biv_monom_power;
       simp add: biv_monom_def mult_monom monom_0 smult_monom)
qed

lemma crossing_power_face_binomial_form:
 "([:[:nu:]:]::complex bivariate)*(crossing_primitive_base alpha q rho s)^e=
   biv_monom nu e 0*(1+biv_monom alpha s rho)^(q*e)"
 by (simp only: crossing_primitive_base_binomial_form power_mult_distrib
   corner_biv_monom_power power_mult[symmetric]; simp add: biv_monom_def monom_0 mult_monom smult_monom)

lemma crossing_binomial_top_point:
 assumes alpha: "alpha\<noteq>0" and rho: "0<rho"
 shows "(s,rho)\<in>biv_support(1+biv_monom alpha s rho)"
proof -
 have one: "(1::complex bivariate)=biv_monom 1 0 0"
   by (simp add: biv_monom_def monom_0 one_pCons)
 show ?thesis using alpha rho by (simp add: biv_support_def crossing_biv_coeff_one)
qed

lemma crossing_binomial_support_bound:
 "biv_support(1+biv_monom alpha s rho)\<subseteq>{(0,0),(s,rho)}"
proof -
 have one: "(1::complex bivariate)=biv_monom 1 0 0"
   by (simp add: biv_monom_def monom_0 one_pCons)
 show ?thesis by (auto simp: biv_support_def crossing_biv_coeff_one split: if_splits)
qed

lemma crossing_power_ending_support:
 fixes F::"complex bivariate"
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and rho: "0<rho"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "(e+s*(q*e),rho*q*e)\<in>biv_support F"
proof -
 let ?H="1+biv_monom alpha s rho"
 have point: "(s,rho)\<in>biv_support ?H" by (rule crossing_binomial_top_point[OF alpha rho])
 have bound: "\<And>u. u\<in>biv_support ?H \<Longrightarrow>pair_weight 0 1 u\<le>pair_weight 0 1 (s,rho)"
   using crossing_binomial_support_bound[where alpha=alpha and s=s and rho=rho]
   by (auto simp: pair_weight_def)
 have unique: "\<And>u. u\<in>biv_support ?H \<Longrightarrow>pair_weight 0 1 u=pair_weight 0 1 (s,rho) \<Longrightarrow>u=(s,rho)"
 proof -
   fix u assume u: "u\<in>biv_support ?H" and eq: "pair_weight 0 1 u=pair_weight 0 1 (s,rho)"
   have "u = (0, 0) \<or> u = (s, rho)"
     using subsetD[OF crossing_binomial_support_bound[where alpha=alpha and s=s and rho=rho] u]
     by blast
   with eq rho show "u = (s, rho)" by (auto simp: pair_weight_def)
 qed
 have occupied: "((q*e)*s,(q*e)*rho)\<in>biv_support(?H^(q*e))"
   using corner_unique_top_power_endpoint[where R="?H" and d="(s,rho)" and rho=0 and sigma=1 and m="q*e", OF point bound unique]
   by (simp only: fst_conv snd_conv)
 have coefficient: "biv_coeff(?H^(q*e)) ((q*e)*s) ((q*e)*rho)\<noteq>0"
   using occupied by (simp add: biv_support_def)
 have shifted: "biv_coeff (biv_monom nu e 0*?H^(q*e)) (e+(q*e)*s) ((q*e)*rho)\<noteq>0"
   using coefficient nu by (simp add: biv_coeff_def biv_monom_def coeff_monom_mult)
 have form: "F=biv_monom nu e 0*?H^(q*e)"
   using face by (simp only: crossing_power_face_binomial_form)
 show ?thesis using shifted
   by (simp only: form biv_support_def mem_Collect_eq fst_conv snd_conv mult.assoc mult.left_commute
       mult.commute not_False_eq_True)
qed

lemma crossing_power_starting_support:
 fixes F::"complex bivariate"
 assumes nu: "nu\<noteq>0" and rho: "0<rho"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "(e,0)\<in>biv_support F"
proof -
 let ?H="1+biv_monom alpha s rho"
 have coeff0: "coeff ?H 0=1" using rho by (simp add: biv_monom_def)
 have form: "F=biv_monom nu e 0*?H^(q*e)"
   using face by (simp only: crossing_power_face_binomial_form)
 have power_coeff: "biv_coeff(?H^(q*e)) 0 0=1"
   by (simp only: biv_coeff_def coeff_0_power coeff0; simp)
 have coefficient: "biv_coeff F e 0=nu"
   using crossing_biv_coeff_monom_left_mult[where c=nu and e=e and H="?H^(q*e)" and i=0 and j=0]
   by (simp only: form add_0_right power_coeff mult_1_right)
 show ?thesis using coefficient nu by (simp add: biv_support_def)
qed

lemma crossingFace_starting_point:
 fixes T::"complex poly_operator" and q rho s e::nat
 assumes T: "T\<in>weyl_algebra" and nu: "nu\<noteq>0" and s: "0<s" and sr: "s<rho" and e: "0<e"
 and face: "leading_form (int rho) (-int s) T=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "(e,0)\<in>biv_support(leading_form (int rho) (-int s) T) \<and>
   (\<forall>u\<in>biv_support(leading_form (int rho) (-int s) T). pair_grade u\<le>pair_grade(e,0))"
proof -
 have rho: "0<rho" using sr by arith
 have point: "(e,0)\<in>biv_support(leading_form (int rho) (-int s) T)"
   by (rule crossing_power_starting_support[OF nu rho face])
 have old: "v_degree (int rho) (-int s) T=int rho*int e"
   using weight_of_mem_leadingForm[OF T point] by (simp add: pair_weight_def mult.commute)
 have bounds: "pair_grade u\<le>pair_grade(e,0)"
   if member: "u\<in>biv_support(leading_form (int rho) (-int s) T)" for u
 proof -
   have weight: "int rho*int(fst u)-int s*int(snd u)=int rho*int e"
     using weight_of_mem_leadingForm[OF T member] by (simp add: old pair_weight_def mult.commute)
   have identity: "int rho*(pair_grade u-int e)=-(int rho-int s)*int(snd u)"
     using weight by (simp add: pair_grade_def algebra_simps; arith)
   have factor: "-(int rho-int s)\<le>0" using sr by simp
   have y_nonnegative: "0\<le>int(snd u)" by simp
   have sign: "-(int rho-int s)*int(snd u)\<le>0"
     by (rule mult_nonpos_nonneg[OF factor y_nonnegative])
   have product: "int rho*(pair_grade u-int e)\<le>0"
     by (simp only: identity; rule sign)
   have nonpos: "pair_grade u-int e\<le>0"
     using product rho by (simp only: mult_le_0_iff; simp; arith)
   show ?thesis using nonpos by (simp add: pair_grade_def)
 qed
 show ?thesis using point bounds by blast
qed

lemma crossingFace_ending_endpoint:
 fixes F::"complex bivariate" and q rho s e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and q: "2\<le>q" and s: "0<s" and e: "0<e"
 and parameter: "(q-1)*rho=q*s+1"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "(e+s*(q*e),rho*q*e)\<in>biv_support F \<and>
   pair_grade(e+s*(q*e),rho*q*e)=-(int e*int rho)"
proof -
 have rho: "0<rho" by (rule purePower_rho_pos[OF q parameter])
 have point: "(e+s*(q*e),rho*q*e)\<in>biv_support F"
   by (rule crossing_power_ending_support[OF alpha nu rho face])
 have identity: "int q*(int rho-int s)=int rho+1"
   by (rule purePower_weight_identity[OF q parameter])
 have scaled: "int e*(int q*(int rho-int s))=int e*(int rho+1)" by (rule arg_cong[OF identity])
 have grade: "pair_grade(e+s*(q*e),rho*q*e)=-(int e*int rho)"
   unfolding pair_grade_def using scaled by (simp add: algebra_simps; arith)
 show ?thesis by (intro conjI) (rule point grade)+
qed


lemma crossing_power_support_weight_bound:
 fixes F::"complex bivariate" and r t D::int
 assumes face: "F=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 and bound: "\<And>u. u\<in>biv_support(1+biv_monom alpha s rho) \<Longrightarrow> pair_weight r t u\<le>D"
 and member: "u\<in>biv_support F"
 shows "pair_weight r t u\<le>r*int e+int(q*e)*D"
proof -
 have monomial: "\<And>v. v\<in>biv_support(biv_monom nu e 0) \<Longrightarrow>pair_weight r t v\<le>r*int e"
   by (auto simp: biv_support_def pair_weight_def mult.commute split: if_splits)
 have powers: "\<And>v. v\<in>biv_support((1+biv_monom alpha s rho)^(q*e)) \<Longrightarrow>pair_weight r t v\<le>int(q*e)*D"
   by (rule corner_support_weight_power[OF bound])
 have product: "u\<in>biv_support(biv_monom nu e 0*(1+biv_monom alpha s rho)^(q*e))"
   using member by (simp only: face crossing_power_face_binomial_form)
 show ?thesis by (rule biv_support_weight_product[OF monomial powers product])
qed

lemma horizontalFace_ending_endpoint:
 fixes F::"complex bivariate" and e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and e: "0<e"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^e"
 shows "(e,2*e)\<in>biv_support F \<and> (\<forall>u\<in>biv_support F. pair_grade(e,2*e)\<le>pair_grade u)"
proof -
 have endpoint: "(e,2*e)\<in>biv_support F"
   using crossing_power_ending_support[where q=2 and rho=1 and s=0, OF alpha nu _ face] by simp
 have bounds: "pair_grade(e,2*e)\<le>pair_grade u" if member: "u\<in>biv_support F" for u
 proof -
   have bx: "\<And>v. v\<in>biv_support(1+biv_monom alpha 0 1) \<Longrightarrow>pair_weight 1 0 v\<le>0"
     using crossing_binomial_support_bound[where alpha=alpha and s=0 and rho=1]
       by (auto simp: pair_weight_def)
   have bnx: "\<And>v. v\<in>biv_support(1+biv_monom alpha 0 1) \<Longrightarrow>pair_weight (-1) 0 v\<le>0"
     using crossing_binomial_support_bound[where alpha=alpha and s=0 and rho=1]
       by (auto simp: pair_weight_def)
   have ybound: "\<And>v. v\<in>biv_support(1+biv_monom alpha 0 1) \<Longrightarrow>pair_weight 0 1 v\<le>1"
     using crossing_binomial_support_bound[where alpha=alpha and s=0 and rho=1]
       by (auto simp: pair_weight_def)
   have x: "int(fst u)\<le>int e" using crossing_power_support_weight_bound[OF face bx member]
     by (simp add: pair_weight_def)
   have nx: "-int(fst u)\<le>-int e" using crossing_power_support_weight_bound[OF face bnx member]
     by (simp add: pair_weight_def)
   have y: "int(snd u)\<le>2*int e" using crossing_power_support_weight_bound[OF face ybound member]
     by (simp add: pair_weight_def)
   show ?thesis unfolding pair_grade_def using x nx y by (simp; arith)
 qed
 show ?thesis using endpoint bounds by blast
qed

lemma horizontalFace_support_two:
 fixes F::"complex bivariate" and e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and e: "0<e"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^e"
 shows "1<card(biv_support F)"
proof -
 have start: "(e,0)\<in>biv_support F" by (rule crossing_power_starting_support[OF nu _ face]) simp
 have finish: "(e,2*e)\<in>biv_support F"
   using horizontalFace_ending_endpoint[OF alpha nu e face] by blast
 have subset: "{(e,0),(e,2*e)}\<subseteq>biv_support F" using start finish by auto
 have cardinal: "card {(e,0),(e,2*e)}\<le>card(biv_support F)"
   by (rule card_mono[OF finite_biv_support subset])
 show ?thesis using cardinal e by simp
qed

lemma crossing_power_strict_endpoints:
 fixes F::"complex bivariate" and q rho s e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and s: "0<s"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "(e,0)\<in>biv_support F \<and> (e+s*(q*e),rho*q*e)\<in>biv_support F"
proof -
 let ?H="1+biv_monom alpha s rho"
 have one_coeff: "biv_coeff (1::complex bivariate) 0 0=1" by (simp add: biv_coeff_def)
 have monomial_zero: "biv_coeff (biv_monom alpha s rho) 0 0=0"
   using s by (simp only: biv_coeff_monom; simp)
 have start0: "biv_coeff ?H 0 0=1"
   by (simp only: biv_coeff_add one_coeff monomial_zero add_0_right)
 have power_coeff: "biv_coeff(?H^(q*e)) 0 0=(biv_coeff ?H 0 0)^(q*e)"
   by (simp only: biv_coeff_def coeff_0_power)
 have startpow: "biv_coeff(?H^(q*e)) 0 0=1"
   by (simp only: power_coeff start0 power_one)
 have form: "F=biv_monom nu e 0*?H^(q*e)"
   using face by (simp only: crossing_power_face_binomial_form)
 have start_coeff: "biv_coeff F e 0=nu"
   using crossing_biv_coeff_monom_left_mult[where c=nu and e=e and H="?H^(q*e)" and i=0 and j=0]
   by (simp only: form add_0_right startpow mult_1_right)
 have start: "(e,0)\<in>biv_support F"
   using start_coeff nu by (simp only: biv_support_def mem_Collect_eq fst_conv snd_conv; simp)
 have one_top_zero: "biv_coeff (1::complex bivariate) s rho=0"
   using s by (simp add: biv_coeff_def)
 have top_coeff: "biv_coeff ?H s rho=alpha"
   by (simp only: biv_coeff_add one_top_zero biv_coeff_monom; simp)
 have top: "(s,rho)\<in>biv_support ?H"
   using top_coeff alpha by (simp only: biv_support_def mem_Collect_eq fst_conv snd_conv; simp)
 have bound: "\<And>u. u\<in>biv_support ?H \<Longrightarrow>pair_weight 1 0 u\<le>pair_weight 1 0 (s,rho)"
   using crossing_binomial_support_bound[where alpha=alpha and s=s and rho=rho]
     by (auto simp: pair_weight_def)
 have unique: "\<And>u. u\<in>biv_support ?H \<Longrightarrow>pair_weight 1 0 u=pair_weight 1 0 (s,rho) \<Longrightarrow>u=(s,rho)"
 proof -
   fix u assume u: "u\<in>biv_support ?H" and eq: "pair_weight 1 0 u=pair_weight 1 0 (s,rho)"
   have "u = (0, 0) \<or> u = (s, rho)"
     using subsetD[OF crossing_binomial_support_bound[where alpha=alpha and s=s and rho=rho] u]
     by blast
   with eq s show "u = (s, rho)" by (auto simp: pair_weight_def)
 qed
 have occupied: "((q*e)*s,(q*e)*rho)\<in>biv_support(?H^(q*e))"
   using corner_unique_top_power_endpoint[where R="?H" and d="(s,rho)" and rho=1 and sigma=0 and m="q*e", OF top bound unique]
   by (simp only: fst_conv snd_conv)
 have nonzero: "biv_coeff(?H^(q*e)) ((q*e)*s) ((q*e)*rho)\<noteq>0"
   using occupied by (simp add: biv_support_def)
 have finish_coeff: "biv_coeff F (e+(q*e)*s) ((q*e)*rho)\<noteq>0"
   using nonzero nu by (simp only: form crossing_biv_coeff_monom_left_mult mult_eq_0_iff; simp)
 have finish: "(e+s*(q*e),rho*q*e)\<in>biv_support F"
   using finish_coeff
     by (simp only: biv_support_def mem_Collect_eq fst_conv snd_conv mult.assoc mult.left_commute
         mult.commute not_False_eq_True)
 show ?thesis using start finish by blast
qed

lemma crossingFace_support_two:
 fixes F::"complex bivariate" and q rho s e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and q: "0<q" and s: "0<s" and e: "0<e"
 and face: "F=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "1<card(biv_support F)"
proof -
 have points: "(e,0)\<in>biv_support F" "(e+s*(q*e),rho*q*e)\<in>biv_support F"
   using crossing_power_strict_endpoints[OF alpha nu s face] by blast+
 have subset: "{(e,0),(e+s*(q*e),rho*q*e)}\<subseteq>biv_support F" using points by auto
 have distinct: "(e,0)\<noteq>(e+s*(q*e),rho*q*e)" using q s e by simp
 have cardinal: "card {(e,0),(e+s*(q*e),rho*q*e)}\<le>card(biv_support F)"
   by (rule card_mono[OF finite_biv_support subset])
 show ?thesis using cardinal distinct by simp
qed

lemma crossingFace_inDir:
 fixes T::"complex poly_operator" and q rho s e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and q: "0<q" and s: "0<s" and e: "0<e"
 and face: "leading_form (int rho) (-int s) T=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "in_direction (int rho) (-int s) T"
 unfolding in_direction_def by (rule crossingFace_support_two[OF alpha nu q s e face])

lemma crossingPair_commonDirection:
 fixes P Q::"complex poly_operator" and p q j rho s::nat
 assumes alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0" and nu: "nu\<noteq>0"
 and p: "0<p" and q: "0<q" and j: "0<j" and s: "0<s"
 and Pface: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 and Qface: "leading_form (int rho) (-int s) Q=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
 shows "in_direction (int rho) (-int s) P \<and> in_direction (int rho) (-int s) Q"
 using crossingFace_inDir[OF alpha mu q s p Pface] crossingFace_inDir[OF alpha nu q s j Qface]
   by blast

section \<open>Horizontal Corner Exclusion\<close>

lemma horizontalPair_corner_contradiction:
 fixes P Q::"complex poly_operator" and p j::nat
 assumes H: "GGVInputs" and alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0" and nu: "nu\<noteq>0"
 and p: "prime p" and j: "1<j" and cop: "coprime j p"
 and Pf: "leading_form 1 0 P=[:[:mu:]:]*(crossing_primitive_base alpha 2 1 0)^p"
 and Qw: "v_degree 1 0 Q=int j"
 and Qf: "leading_form 1 0 Q=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
 and pair: "is_counterexample_pair P Q"
 shows False
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pair by (simp_all add: is_counterexample_pair_def)
 have Pw: "v_degree 1 0 P=int p" by (rule horizontalFace_weight[OF P mu Pf])
 have p2: "2\<le>p" by (rule prime_ge_2_nat[OF p])
 have pp: "0<p" using p2 by arith
 have jp: "0<j" using j by arith
 have dir: "is_direction (1::int) 0" by (simp add: is_direction_def)
 have common: "in_direction 1 0 P" "in_direction 1 0 Q"
   using horizontalFace_support_two[OF alpha mu pp Pf] horizontalFace_support_two[OF alpha nu jp Qf]
   by (simp_all only: in_direction_def)
 have Ppos: "0<v_degree 1 0 P" using pp by (simp only: Pw; simp)
 have Qpos: "0<v_degree 1 0 Q" using jp by (simp only: Qw; simp)
 have Pweight: "v_degree (int 1) (-int 0) P=int p*int 1" using Pw by simp
 have Qweight: "v_degree (int 1) (-int 0) Q=int(1*j)" using Qw by simp
 have ratio: "\<not>v_degree 1 0 P dvd v_degree 1 0 Q" "\<not>v_degree 1 0 Q dvd v_degree 1 0 P"
   "v_degree 1 0 Q*int p=v_degree 1 0 P*int j"
   using primeMate_terminal_signed_ratio[where rho=1 and s=0, OF P Q p j _ cop Pweight Qweight]
     by simp_all
 have ending: "(p,2*p)\<in>biv_support(leading_form 1 0 P)"
   "\<forall>u\<in>biv_support(leading_form 1 0 P). pair_grade(p,2*p)\<le>pair_grade u"
   using horizontalFace_ending_endpoint[OF alpha mu pp Pf] by blast+
 have corner: "GGVPolynomialCornerInput" by (rule GGVInputs_corner[OF H])
 note chosen = corner[unfolded GGVPolynomialCornerInput_def,
   THEN spec[where x=P], THEN spec[where x=Q],
   THEN spec[where x="1::int"], THEN spec[where x="0::int"],
   THEN spec[where x=p], THEN spec[where x="2*p"],
   THEN spec[where x=j], THEN spec[where x=p], THEN spec[where x="2::nat"]]
 have sigma_nonpositive: "(0::int)\<le>0" by simp
 have p_gt_one: "1<p" using p2 by arith
 have h_two: "2\<le>(2::nat)" by simp
 note applied = chosen[THEN mp, OF pair, THEN mp, OF dir,
   THEN mp, OF sigma_nonpositive, THEN mp, OF common(1), THEN mp, OF common(2),
   THEN mp, OF Ppos, THEN mp, OF Qpos, THEN mp, OF ratio(1), THEN mp, OF ratio(2),
   THEN mp, OF ending(1), THEN mp, OF ending(2), THEN mp, OF ratio(3),
   THEN mp, OF j, THEN mp, OF p_gt_one, THEN mp, OF cop, THEN mp, OF h_two]
 have forbidden:
   "\<not>((of_nat p::rat)/ of_nat p= of_nat(2::nat)-1 \<and> (of_nat(2*p)::rat)/ of_nat p= of_nat(2::nat))"
   by (rule applied)
 have pnz: "(of_nat p::rat)\<noteq>0" using pp by simp
 have first: "(of_nat p::rat)/ of_nat p= of_nat(2::nat)-1" using pnz by simp
 have second: "(of_nat(2*p)::rat)/ of_nat p= of_nat(2::nat)" using pnz by (simp add: of_nat_mult)
 show False using forbidden first second by blast
qed

lemma horizontalFace_exclusion:
 fixes P Q::"complex poly_operator" and p::nat
 assumes H: "GGVInputs" and alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0" and p: "prime p"
 and Pf: "leading_form 1 0 P=[:[:mu:]:]*(crossing_primitive_base alpha 2 1 0)^p"
 and pair: "is_counterexample_pair P Q"
 shows False
proof -
 obtain Q' j nu where pair': "is_counterexample_pair P Q'" and j: "1<j" and cop: "coprime j p" and nu: "nu\<noteq>0"
 and Qw: "v_degree 1 0 Q'=int j"
 and Qf: "leading_form 1 0 Q'=[:[:nu:]:]*(crossing_primitive_base alpha 2 1 0)^j"
   using horizontal_prime_terminal[OF H mu p Pf pair] by blast
 show False by (rule horizontalPair_corner_contradiction[OF H alpha mu nu p j cop Pf Qw Qf pair'])
qed

end
