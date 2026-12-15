theory Positive_Fourier_Rectangle
  imports Companion_Endpoint_Geometry Weyl_Symbol_Contractions Poisson_Bracket_Structure
    Face_Slope_Geometry GGV_Companion_Theory Negative_Face_Adjacency
    Fourier_Weyl_Automorphism Ordered_Crossing_Ratios
begin

hide_const (open) Fourier_Weyl_Automorphism.Q

text \<open>Positive companion axis and coordinates, positive integer faces, Fourier
rectangles, boundary occupancy, and singleton case dispatch.\<close>

section \<open>Positive Companion Axis\<close>

text \<open>Support restrictions and axis endpoints for homogeneous companions along
positive-slope faces.\<close>

lemma positive_companion_support_restrict:
 fixes rho sigma::nat and F::"complex bivariate" and e::"nat\<times>nat"
 assumes rho: "0<rho" and slope: "rho<sigma"
   and hom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and occupied: "e\<in>biv_support F"
 shows "snd e=0 \<or> e=(1,1)"
proof -
 have weight: "int rho*int(fst e)+int sigma*int(snd e)=int rho+int sigma"
   using hom occupied by (simp add: weighted_homogeneous_def pair_weight_def mult.commute)
 have rp: "0<(int rho)" using rho by simp
 have sp: "0<(int sigma)" using rho slope by simp
 have rs: "int rho<int sigma" using slope by simp
 show ?thesis
 proof (cases "snd e=0")
   case True then show ?thesis by blast
 next
   case False
   have y: "1\<le>snd e" using False by arith
   have y_eq: "snd e=1"
   proof (rule ccontr)
     assume "snd e\<noteq>1"
     then have two: "2\<le>int(snd e)" using y by arith
     have lower: "2*int sigma\<le>int sigma*int(snd e)"
       using mult_left_mono[OF two, of "int sigma"] sp by simp
     have nonnegative: "0\<le>int rho*int(fst e)" using rp by simp
     show False using weight lower nonnegative rs by linarith
   qed
   have xe: "int rho*int(fst e)=int rho" using weight y_eq by simp
   have x_eq: "fst e=1" using xe rp by simp
   show ?thesis using x_eq y_eq by (simp add: prod_eq_iff)
 qed
qed

lemma positive_companion_has_axis_term:
 fixes rho sigma::nat and R F::"complex bivariate" and m::int
 assumes rho: "0<rho" and slope: "rho<sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)" and companion: "biv_poisson R F=R"
 shows "\<exists>e\<in>biv_support F. snd e=0"
proof (rule ccontr)
 assume absent: "\<not>(\<exists>e\<in>biv_support F. snd e=0)"
 have unique: "e=(1,1)" if "e\<in>biv_support F" for e
   using positive_companion_support_restrict[OF rho slope Fhom that] absent that by blast
 let ?c="biv_coeff F 1 1"
 have mono: "F=biv_monom ?c 1 1"
 proof (rule biv_eqI)
   fix i j
   show "biv_coeff F i j=biv_coeff(biv_monom ?c 1 1) i j"
   proof (cases "(i,j)=(1,1)")
     case True then show ?thesis by simp
   next
     case False
     have "(i,j)\<notin>biv_support F" using unique False by blast
     then show ?thesis using False by (auto simp: biv_support_def)
   qed
 qed
 have scaled: "F=smult [:?c:] (biv_monom 1 1 1)"
   using mono by (simp only: endpoint_biv_smult_monom mult_1_right)
 have action: "biv_poisson R F=smult [:?c:] (biv_poisson R (biv_monom 1 1 1))"
   proof -
  have rewrite: "biv_poisson R F=biv_poisson R (smult [:?c:] (biv_monom 1 1 1))"
   by (rule arg_cong[OF scaled, where f="\<lambda>S. biv_poisson R S"])
  show ?thesis by (rule trans[OF rewrite corner_poisson_smult_right])
 qed
 have coefficient: "?c*(of_nat(snd e)- of_nat(fst e))=1"
   if e: "e\<in>biv_support R" for e
 proof -
   have nz: "biv_coeff R (fst e)(snd e)\<noteq>0" using e by (simp add: biv_support_def)
   have equation: "(?c*(of_nat(snd e)- of_nat(fst e)))*biv_coeff R (fst e)(snd e)=
     1*biv_coeff R (fst e)(snd e)"
     using arg_cong[OF companion, of "\<lambda>p. biv_coeff p (fst e)(snd e)"]
     by (simp only: action biv_coeff_smult poisson_xy_coeff[of R e] mult.assoc mult_1_left)
   show ?thesis using equation nz by simp
 qed
 have nonempty: "biv_support R\<noteq>{}" using face by auto
 obtain d where d: "d\<in>biv_support R" using nonempty by blast
 have c: "?c\<noteq>0" using coefficient[OF d] by auto
 have same: "a=b" if a: "a\<in>biv_support R" and b: "b\<in>biv_support R" for a b
 proof -
   have eq: "(of_nat(snd a)::complex)- of_nat(fst a) = of_nat(snd b)- of_nat(fst b)"
     using coefficient[OF a] coefficient[OF b] c by (metis mult_left_cancel)
   have cast: "(of_int(int(snd a)-int(fst a))::complex) = of_int(int(snd b)-int(fst b))"
     using eq by simp
   have grade: "pair_grade a=pair_grade b" using cast
     by (simp only: of_int_eq_iff pair_grade_def; arith)
   have weight: "pair_weight (int rho) (int sigma) a=pair_weight (int rho) (int sigma) b"
     using Rhom a b by (simp add: weighted_homogeneous_def)
   have sum: "int rho+int sigma\<noteq>0" using rho slope by simp
   show ?thesis by (rule exponent_eq_of_grade_and_weight[OF sum grade weight])
 qed
 have small: "card(biv_support R)\<le>Suc 0"
   by (rule iffD2[OF card_le_Suc0_iff_eq[where A="biv_support R", OF finite_biv_support]])
      (use same in blast)
 show False using small face by arith
qed

lemma positive_companion_first_weight_one:
 fixes rho sigma::nat and R F::"complex bivariate" and m::int
 assumes rho: "0<rho" and slope: "rho<sigma" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)" and companion: "biv_poisson R F=R"
 shows "rho=1 \<and> (\<exists>e\<in>biv_support F. snd e=0)"
proof -
 obtain e where e: "e\<in>biv_support F" and axis: "snd e=0"
   using positive_companion_has_axis_term[OF rho slope Rhom Fhom face companion] by blast
 have at_e: "pair_weight (int rho) (int sigma) e=int rho+int sigma"
   using Fhom e unfolding weighted_homogeneous_def by blast
 have weight: "int rho*int(fst e)=int rho+int sigma"
   using at_e axis by (simp add: pair_weight_def mult.commute)
 have nat_weight: "rho*fst e=rho+sigma" using weight
   by (simp only: of_nat_mult[symmetric] of_nat_add[symmetric] of_nat_eq_iff)
 have divides: "rho dvd sigma"
 proof -
   have divisor: "rho dvd rho*fst e" by (rule dvd_triv_left)
   have "rho dvd rho+sigma" using divisor by (simp only: nat_weight)
   then show ?thesis by simp
 qed
 have "rho=1" by (rule coprime_common_divisor_nat[OF primitive dvd_refl divides])
 then show ?thesis using e axis by blast
qed

lemma positive_companion_root_has_axis_term_of_shape:
 fixes sigma::nat and R::"complex bivariate" and c d::complex
 assumes c: "c\<noteq>0" and R: "R\<noteq>0"
   and companion: "biv_poisson R (biv_monom c (sigma+1) 0+smult [:d:] (biv_monom 1 1 1))=R"
 shows "\<exists>e\<in>biv_support R. snd e=0"
proof (rule ccontr)
 assume absent: "\<not>(\<exists>e\<in>biv_support R. snd e=0)"
 have finite: "finite(snd ` biv_support R)" by simp
 have nonempty: "snd ` biv_support R\<noteq>{}" using R by (simp add: biv_support_empty_iff)
 have attained: "Min(snd ` biv_support R)\<in>snd ` biv_support R"
   by (rule Min_in[OF finite nonempty])
 obtain e where image_eq: "Min(snd ` biv_support R)=snd e" and e: "e\<in>biv_support R"
   using attained by (rule imageE)
 have minimum: "snd e=Min(snd ` biv_support R)" by (rule sym[OF image_eq])
 have bound: "snd e\<le>snd a" if "a\<in>biv_support R" for a
   using Min_le[OF finite imageI[OF that, of snd]] by (simp only: minimum)
 have ep: "0<snd e" using absent e by auto
 let ?i="fst e+sigma"
 let ?j="snd e-1"
 have zero: "biv_coeff R ?i ?j=0"
 proof (rule ccontr)
   assume "biv_coeff R ?i ?j\<noteq>0"
   then have "(?i,?j)\<in>biv_support R" by (simp add: biv_support_def)
   then have at_lower: "snd e\<le>snd(?i,?j)" by (rule bound)
   then have "snd e\<le>snd e-1" by simp
   then show False using ep by arith
 qed
 have add_right: "biv_poisson R (A+B)=biv_poisson R A+biv_poisson R B"
   for A B::"complex bivariate"
 proof -
  have dx_add: "biv_dx(A+B)=biv_dx A+biv_dx B"
   unfolding biv_dx_def by (rule poly_eqI) (simp add: coeff_map_poly pderiv_add)
  have dy_add: "biv_dy(A+B)=biv_dy A+biv_dy B" by (simp add: biv_dy_def pderiv_add)
  show ?thesis by (simp only: biv_poisson_def dx_add dy_add; Groebner_Basis.algebra)
 qed
 have axis_action: "biv_poisson R (biv_monom c (sigma+1) 0)=
   biv_monom (of_nat(sigma+1)*c) sigma 0*biv_dy R"
   by (simp add: biv_poisson_def biv_dx_monom biv_dy_monom mult.commute)
 have axis_coeff: "biv_coeff (biv_poisson R (biv_monom c (sigma+1) 0)) ?i ?j=
   of_nat(sigma+1)*c* of_nat(snd e)*biv_coeff R (fst e)(snd e)"
   using ep
     by (simp only: axis_action biv_coeff_monom_left_mult biv_dy_coeff; simp add: algebra_simps)
 have xy_coeff: "biv_coeff (biv_poisson R (smult [:d:] (biv_monom 1 1 1))) ?i ?j=0"
   by (simp only: corner_poisson_smult_right biv_coeff_smult
     poisson_xy_coeff[of R "(?i,?j)", simplified fst_conv snd_conv] zero mult_zero_right)
 have equation: "of_nat(sigma+1)*c* of_nat(snd e)*biv_coeff R (fst e)(snd e)=0"
   using arg_cong[OF companion, of "\<lambda>p. biv_coeff p ?i ?j"]
   by (simp only: add_right biv_coeff_add axis_coeff xy_coeff zero add_0_right)
 have nz: "biv_coeff R (fst e)(snd e)\<noteq>0" using e by (simp add: biv_support_def)
 have cast_nz: "(of_nat(sigma+1)::complex)\<noteq>0"
   by (simp only: of_nat_eq_0_iff; simp)
 have second_nz: "(of_nat(snd e)::complex)\<noteq>0" using ep
   by (simp only: of_nat_eq_0_iff; arith)
 show False using equation cast_nz c second_nz nz by (simp only: mult_eq_0_iff; blast)
qed

lemma positive_companion_root_has_total_degree_endpoint:
 fixes rho sigma::nat and R F::"complex bivariate" and m::int
 assumes rho: "0<rho" and slope: "rho<sigma" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)" and companion: "biv_poisson R F=R"
 shows "rho=1 \<and> (nat m,0)\<in>biv_support R \<and>
   (\<forall>e\<in>biv_support R. fst e+snd e\<le>nat m) \<and>
   (\<forall>e\<in>biv_support R. fst e+snd e=nat m \<longrightarrow> e=(nat m,0))"
proof -
 have first: "rho=1" and axis: "\<exists>e\<in>biv_support F. snd e=0"
   using positive_companion_first_weight_one[OF rho slope primitive Rhom Fhom face companion]
     by auto
 have sigma: "1<sigma" using slope first by simp
 have Fhom1: "weighted_homogeneous 1 (int sigma) (1+int sigma) F"
   using Fhom first by simp
 have Rhom1: "weighted_homogeneous 1 (int sigma) m R" using Rhom first by simp
 obtain f where f: "f\<in>biv_support F" and fy: "snd f=0" using axis by blast
 have f_weight: "pair_weight 1 (int sigma) f=1+int sigma"
   using Fhom1 f unfolding weighted_homogeneous_def by blast
 have fx_cast: "int(fst f)=int(sigma+1)"
   using f_weight fy by (simp add: pair_weight_def add.commute)
 have fx: "fst f=sigma+1" using fx_cast by simp
 have fpoint: "(sigma+1,0)\<in>biv_support F" using f fx fy by (cases f) simp
 let ?c="biv_coeff F (sigma+1) 0"
 let ?d="biv_coeff F 1 1"
 have c: "?c\<noteq>0" using fpoint by (simp add: biv_support_def)
 have subset: "e=(sigma+1,0) \<or> e=(1,1)" if "e\<in>biv_support F" for e
 proof -
   have restrict: "snd e=0 \<or> e=(1,1)"
     by (rule positive_companion_support_restrict[OF zero_less_one sigma, where F=F])
        (use Fhom1 that in auto)
   have at_e: "pair_weight 1 (int sigma) e=1+int sigma"
     using Fhom1 \<open>e\<in>biv_support F\<close> unfolding weighted_homogeneous_def by blast
   have "fst e=sigma+1" if "snd e=0"
     using at_e that by (simp add: pair_weight_def; arith)
   then show ?thesis using restrict by (cases e) auto
 qed
 have shape: "F=biv_monom ?c (sigma+1) 0+smult [:?d:] (biv_monom 1 1 1)"
 proof (rule biv_eqI)
   fix i j
   show "biv_coeff F i j=biv_coeff (biv_monom ?c (sigma+1) 0+smult [:?d:] (biv_monom 1 1 1)) i j"
   proof (cases "(i,j)=(sigma+1,0)")
     case True then show ?thesis by simp
   next
     case not_axis: False
     show ?thesis
     proof (cases "(i,j)=(1,1)")
       case True then show ?thesis by simp
     next
       case False
       have "(i,j)\<notin>biv_support F" using subset not_axis False by blast
       then show ?thesis using not_axis False by (auto simp: biv_support_def)
     qed
   qed
 qed
 have R: "R\<noteq>0" using face by auto
 have action: "biv_poisson R (biv_monom ?c (sigma+1) 0+smult [:?d:] (biv_monom 1 1 1))=R"
   by (rule trans[OF arg_cong[OF shape[symmetric], where f="\<lambda>S. biv_poisson R S"] companion])
 obtain e where e: "e\<in>biv_support R" and ey: "snd e=0"
   using positive_companion_root_has_axis_term_of_shape[OF c R action] by blast
 have e_weight: "pair_weight 1 (int sigma) e=m"
   using Rhom1 e unfolding weighted_homogeneous_def by blast
 have em: "int(fst e)=m" using e_weight ey by (simp add: pair_weight_def)
 have m: "0\<le>m" using em by arith
 have cast: "int(nat m)=m" using m by simp
 have ex: "fst e=nat m" using em cast by simp
 have endpoint: "(nat m,0)\<in>biv_support R" using e ex ey by (cases e) simp
 have bound: "fst z+snd z\<le>nat m" if "z\<in>biv_support R" for z
 proof -
   have weight: "int(fst z)+int sigma*int(snd z)=m"
     using Rhom1 that unfolding weighted_homogeneous_def
     by (auto simp: pair_weight_def)
   have sigma_one: "(1::int)\<le>int sigma" using sigma by simp
   have lower: "int(snd z)\<le>int sigma*int(snd z)"
     using mult_right_mono[OF sigma_one, of "int(snd z)"]
     by (simp only: mult_1_left; simp)
   have "int(fst z)+int(snd z)\<le>int(nat m)" using weight lower cast by linarith
   then show ?thesis by (simp only: of_nat_add[symmetric] of_nat_le_iff)
 qed
 have unique: "z=(nat m,0)" if z: "z\<in>biv_support R" and total: "fst z+snd z=nat m" for z
 proof -
   have weight: "int(fst z)+int sigma*int(snd z)=m"
     using Rhom1 z unfolding weighted_homogeneous_def
     by (auto simp: pair_weight_def)
   have degree: "int(fst z)+int(snd z)=m"
     using arg_cong[OF total, where f=int] cast
     by (simp only: of_nat_add)
   have product: "(int sigma-1)*int(snd z)=0"
   proof -
     have "(int sigma-1)*int(snd z)=
       (int(fst z)+int sigma*int(snd z))-(int(fst z)+int(snd z))"
       by (simp add: algebra_simps)
     also have "...=0" by (simp only: weight degree diff_self)
     finally show ?thesis .
   qed
   have sy: "snd z=0" using product sigma by auto
   have sx: "fst z=nat m" using total sy by simp
   show ?thesis using sx sy by (simp add: prod_eq_iff)
 qed
 show ?thesis using first endpoint bound unique by blast
qed

lemma positive_companion_root_power_has_axis_endpoint:
 fixes rho sigma k::nat and R F::"complex bivariate" and m::int
 assumes rho: "0<rho" and slope: "rho<sigma" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)" and companion: "biv_poisson R F=R"
 shows "(k*nat m,0)\<in>biv_support(R^k)"
proof -
 have data: "(nat m,0)\<in>biv_support R \<and>
   (\<forall>e\<in>biv_support R. fst e+snd e\<le>nat m) \<and>
   (\<forall>e\<in>biv_support R. fst e+snd e=nat m \<longrightarrow> e=(nat m,0))"
   using positive_companion_root_has_total_degree_endpoint[OF rho slope primitive Rhom Fhom face companion]
     by blast
 have bound: "pair_weight 1 1 e\<le>pair_weight 1 1 (nat m,0)" if "e\<in>biv_support R" for e
 proof -
   have natural: "fst e+snd e\<le>nat m" using data that by blast
   have integer: "int(fst e+snd e)\<le>int(nat m)" using natural by (simp only: of_nat_le_iff)
   show ?thesis using integer
     by (simp only: pair_weight_def fst_conv snd_conv mult_1_left mult_1_right of_nat_0 add_0_right
         of_nat_add)
 qed
 have unique: "e=(nat m,0)"
   if "e\<in>biv_support R" and "pair_weight 1 1 e=pair_weight 1 1 (nat m,0)" for e
 proof -
   have natural: "fst e+snd e=nat m" using that(2)
     by (simp only: pair_weight_def fst_conv snd_conv mult_1_left mult_1_right of_nat_0 add_0_right
         of_nat_add[symmetric] of_nat_eq_iff)
   show ?thesis using data that(1) natural by blast
 qed
 show ?thesis
   using corner_unique_top_power_endpoint[where R=R and rho=1 and sigma=1 and d="(nat m,0)" and m=k, OF conjunct1[OF data] bound unique]
   by (simp only: fst_conv snd_conv mult_zero_right)
qed

lemma positive_companion_leadingFace_has_axis_endpoint:
 fixes P::"complex poly_operator" and rho sigma k::nat
   and R F::"complex bivariate" and m::int and mu::complex
 assumes rho: "0<rho" and slope: "rho<sigma" and mu: "mu\<noteq>0" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)"
   and shape: "leading_form (int rho) (int sigma) P=smult [:mu:] (R^k)"
   and companion: "biv_poisson R F=R"
 shows "rho=1 \<and> (k*nat m,0)\<in>biv_support(leading_form (int rho) (int sigma) P)"
proof -
 have first: "rho=1"
   using positive_companion_first_weight_one[OF rho slope primitive Rhom Fhom face companion]
     by blast
 have power: "(k*nat m,0)\<in>biv_support(R^k)"
   by (rule positive_companion_root_power_has_axis_endpoint[OF rho slope primitive Rhom Fhom face companion])
 have support: "biv_support(smult [:mu:] (R^k))=biv_support(R^k)"
   using mu by (auto simp: biv_support_def)
 have endpoint: "(k*nat m,0)\<in>biv_support(leading_form (int rho) (int sigma) P)"
   using power by (simp only: shape support)
 show ?thesis using first endpoint by blast
qed

section \<open>Positive Companion Coordinates\<close>

lemma positive_companion_symbol_totalDegree_bound:
 fixes P::"complex poly_operator" and rho sigma k::nat
   and R F::"complex bivariate" and m::int and mu::complex
 assumes rho: "0<rho" and slope: "rho<sigma" and mu: "mu\<noteq>0" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)"
   and shape: "leading_form (int rho) (int sigma) P=smult [:mu:] (R^k)"
   and companion: "biv_poisson R F=R"
 shows "rho=1 \<and> (k*nat m,0)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol P). fst e+snd e\<le>k*nat m)"
proof -
 have first: "rho=1" and endpoint: "(k*nat m,0)\<in>biv_support(leading_form (int rho) (int sigma) P)"
   using positive_companion_leadingFace_has_axis_endpoint[OF rho slope mu primitive Rhom Fhom face shape companion]
     by auto
 have endpoint1: "(k*nat m,0)\<in>biv_support(leading_form 1 (int sigma) P)"
   using endpoint first by simp
 have data: "(k*nat m,0)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>e\<in>biv_support(pbw_symbol P). rationalNewtonWeight (of_nat sigma) e \<le> of_nat(k*nat m))"
   using iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma="int sigma" and a="(k*nat m,0)", OF zero_less_one] endpoint1]
   by (simp add: rationalNewtonWeight_def)
 have lower: "(of_nat(fst e)+ of_nat(snd e)::rat)\<le>rationalNewtonWeight (of_nat sigma) e" for e
 proof -
   have sp: "(1::rat) \<le> of_nat sigma" using slope first by simp
   have sy: "(0::rat) \<le> of_nat(snd e)" by simp
   have "(of_nat(snd e)::rat) \<le> of_nat sigma* of_nat(snd e)"
     using mult_right_mono[OF sp sy] by simp
   then show ?thesis by (simp add: rationalNewtonWeight_def)
 qed
 have bound: "fst e+snd e\<le>k*nat m" if "e\<in>biv_support(pbw_symbol P)" for e
 proof -
   have "(of_nat(fst e)+ of_nat(snd e)::rat) \<le> of_nat(k*nat m)"
     using lower[of e] data that by (meson order_trans)
   then show ?thesis by (simp only: of_nat_add[symmetric] of_nat_le_iff)
 qed
 show ?thesis using first data bound by blast
qed

lemma positive_companion_totalDeg_eq_axis_intercept:
 fixes P::"complex poly_operator" and rho sigma k::nat
   and R F::"complex bivariate" and m::int and mu::complex
 assumes rho: "0<rho" and slope: "rho<sigma" and mu: "mu\<noteq>0" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)"
   and shape: "leading_form (int rho) (int sigma) P=smult [:mu:] (R^k)"
   and companion: "biv_poisson R F=R"
 shows "rho=1 \<and> total_degree P=k*nat m"
proof -
 have first: "rho=1" and endpoint: "(k*nat m,0)\<in>biv_support(pbw_symbol P)"
   and bound: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst e+snd e\<le>k*nat m"
   using positive_companion_symbol_totalDegree_bound[OF rho slope mu primitive Rhom Fhom face shape companion]
     by blast+
 let ?S="insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P))"
 have finite: "finite ?S" by simp
 have member: "k*nat m\<in>?S" using imageI[OF endpoint, where f="\<lambda>e. fst e+snd e"] by simp
 have upper: "n\<le>k*nat m" if "n\<in>?S" for n using that bound by auto
 have maximum: "Max ?S=k*nat m"
 proof (rule Max_eqI)
  show "finite ?S" by (rule finite)
  show "\<And>y. y\<in>?S \<Longrightarrow> y\<le>k*nat m" by (rule upper)
  show "k*nat m\<in>?S" by (rule member)
 qed
 show ?thesis using first maximum by (simp only: total_degree_def)
qed

lemma positive_companion_shared_diagonal_point_y_eq_zero:
 fixes P::"complex poly_operator" and rho sigma k a b::nat
   and R F::"complex bivariate" and m::int and mu::complex
 assumes rho: "0<rho" and slope: "rho<sigma" and mu: "mu\<noteq>0" and primitive: "coprime rho sigma"
   and Rhom: "weighted_homogeneous (int rho) (int sigma) m R"
   and Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and face: "1<card(biv_support R)"
   and shape: "leading_form (int rho) (int sigma) P=smult [:mu:] (R^k)"
   and companion: "biv_poisson R F=R" and diagonal: "total_degree P=a+b"
   and shared: "(a,b)\<in>biv_support(leading_form (int rho) (int sigma) P)"
 shows "b=0"
proof -
 have first: "rho=1" and endpoint: "(k*nat m,0)\<in>biv_support(leading_form (int rho) (int sigma) P)"
   using positive_companion_leadingFace_has_axis_endpoint[OF rho slope mu primitive Rhom Fhom face shape companion]
     by auto
 have degree: "total_degree P=k*nat m"
   using positive_companion_totalDeg_eq_axis_intercept[OF rho slope mu primitive Rhom Fhom face shape companion]
     by blast
 have weights:
   "pair_weight (int rho) (int sigma) (a,b)=pair_weight (int rho) (int sigma) (k*nat m,0)"
   using shared endpoint by (simp add: leading_form_def weighted_component_support)
 have equation: "int a+int sigma*int b=int(k*nat m)"
   using weights first by (simp add: pair_weight_def mult.commute)
 have natural_total: "k*nat m=a+b" by (rule trans[OF degree[symmetric] diagonal])
 have total: "int(k*nat m)=int a+int b"
  using arg_cong[OF natural_total, where f=int] by (simp only: of_nat_add)
 have product: "(int sigma-1)*int b=0" using equation total by (simp add: algebra_simps; linarith)
 show ?thesis using product first slope by auto
qed

lemma preliminary_positive_face_shared_diagonal_point_y_eq_zero:
 fixes P Q::"complex poly_operator" and rho sigma a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rho: "0<rho" and slope: "rho<sigma" and primitive: "coprime rho sigma"
   and direction: "is_direction (int rho) (int sigma)"
   and face: "1<card(biv_support(leading_form (int rho) (int sigma) P))"
   and diagonal: "total_degree P=a+b"
   and shared: "(a,b)\<in>biv_support(leading_form (int rho) (int sigma) P)"
 shows "b=0"
proof -
 obtain F where Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and companion:
     "biv_poisson (leading_form (int rho) (int sigma) P) F=leading_form (int rho) (int sigma) P"
   using source pair direction unfolding GGVPreliminaryCompanionInput_def by blast
 have Rhom: "weighted_homogeneous (int rho) (int sigma) (v_degree (int rho) (int sigma) P)
   (leading_form (int rho) (int sigma) P)"
   by (simp only: leading_form_def; rule weighted_component_homogeneous)
 show ?thesis
   by (rule positive_companion_shared_diagonal_point_y_eq_zero[where R="leading_form (int rho) (int sigma) P"
     and F=F and m="v_degree (int rho) (int sigma) P" and k=1 and mu=1,
     OF rho slope one_neq_zero primitive Rhom Fhom face _ companion diagonal shared])
     (simp only: power_one_right pCons_one smult_1_left)
qed

lemma positive_rational_direction:
 fixes t::rat
 assumes above: "1<t"
 shows "\<exists>rho sigma::nat. 0<rho \<and> rho<sigma \<and> coprime rho sigma \<and>
   is_direction (int rho) (int sigma) \<and> (of_nat sigma/ of_nat rho::rat)=t"
proof -
 obtain a b where quotient: "quotient_of t=(a,b)" by (cases "quotient_of t") auto
 have b: "0<b" by (rule quotient_of_denom_pos[OF quotient])
 have ratio: "t=(of_int a/ of_int b::rat)" by (rule quotient_of_div[OF quotient])
 have ab_cast: "(of_int b::rat) < of_int a" using above b by (simp add: ratio less_divide_eq)
 have ab: "b<a" using ab_cast by simp
 have a: "0<a" using b ab by arith
 have primitive: "coprime a b" by (rule quotient_of_coprime[OF quotient])
 have cast_a: "int(nat a)=a" using a by simp
 have cast_b: "int(nat b)=b" using b by simp
 have integer: "coprime (int(nat a)) (int(nat b))"
   using primitive by (simp only: cast_a cast_b)
 have natural: "coprime (nat b) (nat a)"
   using integer by (simp only: coprime_int_iff coprime_commute)
 have direction: "is_direction (int(nat b)) (int(nat a))"
   using natural a b by (simp add: is_direction_def coprime_iff_gcd_eq_1)
 show ?thesis by (intro exI[of _ "nat b"] exI[of _ "nat a"])
   (use a b ab ratio natural direction in auto)
qed

lemma preliminary_companion_support_second_coord_le:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and diagonal: "total_degree P=a+b" and diagonal_member: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)"
   and b: "0<b"
 shows "\<forall>e\<in>biv_support(pbw_symbol P). snd e\<le>b"
proof (rule ballI)
 fix e assume e: "e\<in>biv_support(pbw_symbol P)"
 show "snd e\<le>b"
 proof (rule ccontr)
   assume negative: "\<not>snd e\<le>b"
   have strict: "b<snd e" using negative by arith
   have above: "\<exists>e\<in>biv_support(pbw_symbol P). snd(a,b)<snd e"
     by (rule bexI[where x=e]) (use strict e in simp_all)
   have last: "snd z\<le>snd(a,b)" if "z\<in>biv_support(leading_form 1 1 P)" for z
     using unique[OF that] by simp
   obtain t c where t: "1<t"
     and bound:
       "\<forall>z\<in>biv_support(pbw_symbol P). rationalNewtonWeight t z\<le>rationalNewtonWeight t (a,b)"
     and c: "c\<in>biv_support(pbw_symbol P)" and cb: "b<snd c"
     and tie: "rationalNewtonWeight t c=rationalNewtonWeight t (a,b)"
     using leadingFace_exists_first_upward_tilt[where P=P and rho=1 and sigma=1 and a="(a,b)", OF zero_less_one diagonal_member last above]
     by auto
   obtain rho sigma::nat where rho: "0<rho" and slope: "rho<sigma" and primitive: "coprime rho sigma"
     and direction: "is_direction (int rho) (int sigma)"
     and ratio: "(of_nat sigma/ of_nat rho::rat)=t"
     using positive_rational_direction[OF t] by blast
   have raw: "(a,b)\<in>biv_support(pbw_symbol P)"
     using diagonal_member by (simp add: leading_form_def weighted_component_support)
   have rho_int: "0<int rho" using rho by simp
   have ratio_int: "(of_int(int sigma)/ of_int(int rho)::rat)=t" using ratio by simp
   have ap: "(a,b)\<in>biv_support(leading_form (int rho) (int sigma) P)"
     by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int sigma", OF rho_int] ratio_int;
       rule conjI[OF raw bound])
   have cbound: "\<forall>z\<in>biv_support(pbw_symbol P). rationalNewtonWeight t z\<le>rationalNewtonWeight t c"
     using bound tie by simp
   have cp: "c\<in>biv_support(leading_form (int rho) (int sigma) P)"
     by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int sigma", OF rho_int] ratio_int;
       rule conjI[OF c cbound])
   have distinct: "(a,b)\<noteq>c" using cb by auto
   have face: "1<card(biv_support(leading_form (int rho) (int sigma) P))"
   proof (rule ccontr)
     assume "\<not>1<card(biv_support(leading_form (int rho) (int sigma) P))"
     then have small: "card(biv_support(leading_form (int rho) (int sigma) P))\<le>Suc 0" by arith
     have all_equal: "\<forall>x\<in>biv_support(leading_form (int rho) (int sigma) P).
       \<forall>y\<in>biv_support(leading_form (int rho) (int sigma) P). x=y"
       by (rule iffD1[OF card_le_Suc0_iff_eq[where A="biv_support(leading_form (int rho) (int sigma) P)", OF finite_biv_support] small])
     show False using all_equal ap cp distinct by blast
   qed
   have "b=0"
     by (rule preliminary_positive_face_shared_diagonal_point_y_eq_zero[OF source pair rho slope primitive direction face diagonal ap])
   then show False using b by arith
 qed
qed

lemma preliminary_positive_face_total_degree_axis_endpoint:
 fixes P Q::"complex poly_operator" and rho sigma::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rho: "0<rho" and slope: "rho<sigma" and primitive: "coprime rho sigma"
   and direction: "is_direction (int rho) (int sigma)"
   and face: "1<card(biv_support(leading_form (int rho) (int sigma) P))"
 shows "rho=1 \<and> (total_degree P,0)\<in>biv_support(leading_form (int rho) (int sigma) P)"
proof -
 obtain F where Fhom: "weighted_homogeneous (int rho) (int sigma) (int rho+int sigma) F"
   and companion:
     "biv_poisson (leading_form (int rho) (int sigma) P) F=leading_form (int rho) (int sigma) P"
   using source pair direction unfolding GGVPreliminaryCompanionInput_def by blast
 have Rhom: "weighted_homogeneous (int rho) (int sigma) (v_degree (int rho) (int sigma) P)
   (leading_form (int rho) (int sigma) P)"
   by (simp only: leading_form_def; rule weighted_component_homogeneous)
 have shape: "leading_form (int rho) (int sigma) P=
   smult [:1:] ((leading_form (int rho) (int sigma) P)^1)"
   by (simp only: power_one_right pCons_one smult_1_left)
 have first: "rho=1" and endpoint:
   "(nat(v_degree (int rho) (int sigma) P),0)\<in>biv_support(leading_form (int rho) (int sigma) P)"
   using positive_companion_leadingFace_has_axis_endpoint[where R="leading_form (int rho) (int sigma) P"
     and F=F and m="v_degree (int rho) (int sigma) P" and k=1 and mu=1,
     OF rho slope one_neq_zero primitive Rhom Fhom face shape companion]
   by (auto simp only: mult_1_left)
 have degree: "total_degree P=nat(v_degree (int rho) (int sigma) P)"
   using positive_companion_totalDeg_eq_axis_intercept[where R="leading_form (int rho) (int sigma) P"
     and F=F and m="v_degree (int rho) (int sigma) P" and k=1 and mu=1,
     OF rho slope one_neq_zero primitive Rhom Fhom face shape companion]
   by (simp only: mult_1_left)
 show ?thesis using first endpoint degree by simp
qed

lemma preliminary_positive_last_point_y_bound:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and sigma: "1\<le>sigma" and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
   and last: "\<And>e. e\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> snd e\<le>b"
   and b: "0<b"
 shows "\<forall>e\<in>biv_support(pbw_symbol P). snd e\<le>b"
proof (rule ballI)
 fix e assume e: "e\<in>biv_support(pbw_symbol P)"
 show "snd e\<le>b"
 proof (rule ccontr)
   assume negative: "\<not>snd e\<le>b"
   have strict: "b<snd e" using negative by arith
   have above: "\<exists>e\<in>biv_support(pbw_symbol P). snd(a,b)<snd e"
     by (rule bexI[where x=e]) (use strict e in simp_all)
   obtain t c where t: "of_nat sigma<t"
     and bound:
       "\<forall>z\<in>biv_support(pbw_symbol P). rationalNewtonWeight t z\<le>rationalNewtonWeight t (a,b)"
     and c: "c\<in>biv_support(pbw_symbol P)" and cb: "b<snd c"
     and tie: "rationalNewtonWeight t c=rationalNewtonWeight t (a,b)"
     using leadingFace_exists_first_upward_tilt[where P=P and rho=1 and sigma="int sigma" and a="(a,b)",
       OF zero_less_one member _ above] last by auto
   have tone: "1<t" using t sigma by (simp; linarith)
   obtain rho tau::nat where rho: "0<rho" and slope: "rho<tau" and primitive: "coprime rho tau"
     and direction: "is_direction (int rho) (int tau)" and ratio: "(of_nat tau/ of_nat rho::rat)=t"
     using positive_rational_direction[OF tone] by blast
   have raw: "(a,b)\<in>biv_support(pbw_symbol P)"
     using member by (simp add: leading_form_def weighted_component_support)
   have rp: "0<int rho" using rho by simp
   have ratio_int: "(of_int(int tau)/ of_int(int rho)::rat)=t" using ratio by simp
   have ap: "(a,b)\<in>biv_support(leading_form (int rho) (int tau) P)"
     by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int tau", OF rp] ratio_int;
       rule conjI[OF raw bound])
   have cp: "c\<in>biv_support(leading_form (int rho) (int tau) P)"
     by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int tau", OF rp] ratio_int;
       use c bound tie in auto)
   have face: "1<card(biv_support(leading_form (int rho) (int tau) P))"
   proof (rule ccontr)
     assume "\<not>1<card(biv_support(leading_form (int rho) (int tau) P))"
     then have small: "card(biv_support(leading_form (int rho) (int tau) P))\<le>Suc 0" by arith
     have equal: "\<forall>x\<in>biv_support(leading_form (int rho) (int tau) P).
       \<forall>y\<in>biv_support(leading_form (int rho) (int tau) P). x=y"
       by (rule iffD1[OF card_le_Suc0_iff_eq[where A="biv_support(leading_form (int rho) (int tau) P)", OF finite_biv_support] small])
     show False using equal ap cp cb by auto
   qed
   have axis: "(total_degree P,0)\<in>biv_support(leading_form (int rho) (int tau) P)"
     using preliminary_positive_face_total_degree_axis_endpoint[OF source pair rho slope primitive direction face]
       by blast
   have axis_raw: "(total_degree P,0)\<in>biv_support(pbw_symbol P)"
     using axis by (simp add: leading_form_def weighted_component_support)
   have axis_bound: "rationalNewtonWeight t (a,b) \<le> of_nat(total_degree P)"
     using axis ap
       by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int tau", OF rp] ratio_int;
       auto simp: rationalNewtonWeight_def)
   have old_bound: "of_nat(total_degree P) \<le> of_nat a+(of_nat sigma::rat)* of_nat b"
     using member axis_raw
       by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma="int sigma", OF zero_less_one];
       auto simp: rationalNewtonWeight_def)
   have product: "0<(t- of_nat sigma)*(of_nat b::rat)" using t b by (intro mult_pos_pos) simp_all
   show False using axis_bound old_bound product
     by (simp add: rationalNewtonWeight_def algebra_simps; linarith)
 qed
qed

section \<open>Positive Integer Face\<close>

lemma native_positive_rational_tie_integer_face:
 fixes P Q::"complex poly_operator" and t::rat and u v::"nat\<times>nat"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and t: "1<t" and u: "u\<in>biv_support(pbw_symbol P)" and v: "v\<in>biv_support(pbw_symbol P)"
 and upper: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> rationalNewtonWeight t d\<le>rationalNewtonWeight t u"
 and tie: "rationalNewtonWeight t v=rationalNewtonWeight t u" and distinct: "u\<noteq>v"
 shows "\<exists>tau::nat. 1<tau \<and> (of_nat tau::rat)=t \<and> in_direction 1 (int tau) P \<and>
   u\<in>biv_support(leading_form 1 (int tau) P)"
proof -
 obtain rho tau::nat where rho: "0<rho" and slope: "rho<tau" and primitive: "coprime rho tau"
 and direction: "is_direction (int rho) (int tau)" and ratio: "(of_nat tau/ of_nat rho::rat)=t"
   using positive_rational_direction[OF t] by blast
 have rp: "0<int rho" using rho by simp
 have ratiocast: "(of_int(int tau)/ of_int(int rho)::rat)=t" using ratio by simp
 have uf: "u\<in>biv_support(leading_form (int rho) (int tau) P)"
   by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int tau", OF rp] ratiocast;
     use u upper in blast)
 have vf: "v\<in>biv_support(leading_form (int rho) (int tau) P)"
   by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho="int rho" and sigma="int tau", OF rp] ratiocast;
     use v upper tie in auto)
 have face: "1<card(biv_support(leading_form (int rho) (int tau) P))"
 proof (rule ccontr)
   assume "\<not>1<card(biv_support(leading_form (int rho) (int tau) P))"
   then have small: "card(biv_support(leading_form (int rho) (int tau) P))\<le>1" by arith
   have smallSuc: "card(biv_support(leading_form (int rho) (int tau) P))\<le>Suc 0"
     using small by (simp only: One_nat_def)
   have same: "\<forall>x\<in>biv_support(leading_form (int rho) (int tau) P).
     \<forall>y\<in>biv_support(leading_form (int rho) (int tau) P). x=y"
     by (rule iffD1[OF card_le_Suc0_iff_eq[where A="biv_support(leading_form (int rho) (int tau) P)", OF finite_biv_support] smallSuc])
   show False using same uf vf distinct by blast
 qed
 have rhoone: "rho=1"
   using preliminary_positive_face_total_degree_axis_endpoint[OF source pair rho slope primitive direction face]
     by blast
 show ?thesis
   by (intro exI[of _ tau]) (use slope ratio face uf rhoone in \<open>auto simp: in_direction_def\<close>)
qed

lemma preliminary_positive_singleton_next_integer_face:
 fixes P Q::"complex poly_operator" and sigma a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1\<le>sigma" and bp: "0<b"
 and member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 (int sigma) P) \<Longrightarrow> d=(a,b)"
 and bad: "\<exists>d\<in>biv_support(pbw_symbol P). a+b<fst d+snd d"
 shows "\<exists>tau::nat. 1<tau \<and> tau<sigma \<and> in_direction 1 (int tau) P \<and>
   (a,b)\<in>biv_support(leading_form 1 (int tau) P)"
proof -
 have ybound: "\<forall>d\<in>biv_support(pbw_symbol P). snd d\<le>b"
   by (rule preliminary_positive_last_point_y_bound[OF source pair sigma member _ bp])
      (use unique in auto)
 have old: "(a,b)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight (of_nat sigma) d\<le>rationalNewtonWeight (of_nat sigma) (a,b))"
   using member
     by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma="int sigma", OF zero_less_one]; simp)
 obtain d where d: "d\<in>biv_support(pbw_symbol P)" and excess: "a+b<fst d+snd d" using bad by blast
 have dy: "snd d\<le>b" using ybound d by blast
 have lower: "snd d<b"
 proof (rule ccontr)
   assume "\<not>snd d<b"
   then have equal: "snd d=b" using dy by arith
   have raw: "rationalNewtonWeight (of_nat sigma) d\<le>rationalNewtonWeight (of_nat sigma) (a,b)"
     by (rule bspec[OF conjunct2[OF old] d])
   have cast: "(of_nat(fst d)::rat)\<le> of_nat a"
     using raw by (simp only: rationalNewtonWeight_def fst_conv snd_conv equal; linarith)
   have dx: "fst d\<le>a" using cast by simp
   show False using dx equal excess by arith
 qed
 have first: "snd(a,b)\<le>snd p" if "p\<in>biv_support(leading_form 1 (int sigma) P)" for p
   using unique[OF that] by simp
 have below: "\<exists>p\<in>biv_support(pbw_symbol P). snd p<snd(a,b)"
   by (rule bexI[where x=d]) (use lower d in simp_all)
 have tilt: "\<exists>t::rat. t< of_nat sigma \<and>
   (\<forall>p\<in>biv_support(pbw_symbol P). rationalNewtonWeight t p\<le>rationalNewtonWeight t (a,b)) \<and>
   (\<exists>c\<in>biv_support(pbw_symbol P). snd c<b \<and> rationalNewtonWeight t c=rationalNewtonWeight t (a,b))"
   using leadingFace_exists_first_downward_tilt[where P=P and rho=1 and sigma="int sigma" and a="(a,b)",
     OF zero_less_one member first below] by simp
 obtain t c where small: "t<(of_nat sigma::rat)"
 and bound: "\<forall>z\<in>biv_support(pbw_symbol P). rationalNewtonWeight t z\<le>rationalNewtonWeight t (a,b)"
 and c: "c\<in>biv_support(pbw_symbol P)" and cy: "snd c<b"
 and tie: "rationalNewtonWeight t c=rationalNewtonWeight t (a,b)"
   using tilt by blast
 have tone: "1<t"
 proof (rule ccontr)
   assume "\<not>1<t"
   then have tl: "t\<le>1" by simp
   have dycast: "(of_nat(snd d)::rat)\<le> of_nat b" using dy by simp
   have prod: "0\<le>(1-t)*((of_nat b::rat)- of_nat(snd d))"
     by (rule mult_nonneg_nonneg) (use tl dycast in linarith)+
   have raw: "rationalNewtonWeight t d\<le>rationalNewtonWeight t (a,b)" using bound d by blast
   have sum: "(of_nat a::rat)+ of_nat b< of_nat(fst d)+ of_nat(snd d)"
     using excess by (simp only: of_nat_add[symmetric]; simp)
   show False using raw prod sum
     by (simp only: rationalNewtonWeight_def fst_conv snd_conv algebra_simps; linarith)
 qed
 have distinct: "(a,b)\<noteq>c" using cy by auto
 obtain tau::nat where tau: "1<tau" and ratio: "(of_nat tau::rat)=t"
 and face: "in_direction 1 (int tau) P" and point: "(a,b)\<in>biv_support(leading_form 1 (int tau) P)"
   using native_positive_rational_tie_integer_face[OF source pair tone _ c _ tie distinct] old bound
     by blast
 have decrease: "tau<sigma" using small by (simp only: ratio[symmetric]; simp)
 show ?thesis using tau decrease face point by blast
qed

lemma preliminary_axis_diagonal_first_positive_face:
 fixes P Q::"complex poly_operator" and a::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and member: "(a,0)\<in>biv_support(leading_form 1 1 P)"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> d=(a,0)"
 and above: "\<exists>d\<in>biv_support(pbw_symbol P). 0<snd d"
 shows "\<exists>sigma::nat. 1<sigma \<and> in_direction 1 (int sigma) P \<and>
   (a,0)\<in>biv_support(leading_form 1 (int sigma) P)"
proof -
 obtain t c where t: "1<t"
 and bound: "\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight t d\<le>rationalNewtonWeight t (a,0)"
 and c: "c\<in>biv_support(pbw_symbol P)" and cy: "0<snd c"
 and tie: "rationalNewtonWeight t c=rationalNewtonWeight t (a,0)"
   using leadingFace_exists_first_upward_tilt[where P=P and rho=1 and sigma=1 and a="(a,0)", OF zero_less_one member _] unique above
     by auto
 have raw: "(a,0)\<in>biv_support(pbw_symbol P)" using member
   by (simp add: leading_form_def weighted_component_support)
 have distinct: "(a,0)\<noteq>c" using cy by auto
 show ?thesis
   using native_positive_rational_tie_integer_face[OF source pair t raw c _ tie distinct] bound
     by blast
qed

lemma preliminary_axis_diagonal_positive_face:
 fixes P Q::"complex poly_operator" and a::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and member: "(a,0)\<in>biv_support(leading_form 1 1 P)"
 and unique: "\<And>d. d\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> d=(a,0)"
 shows "\<exists>sigma::nat. 1<sigma \<and> in_direction 1 (int sigma) P \<and>
   (a,0)\<in>biv_support(leading_form 1 (int sigma) P)"
proof -
 obtain d where d: "d\<in>biv_support(pbw_symbol P)" and negative: "pair_grade d<0"
   using ggv_grades_opposite_proved pair by blast
 have strict: "fst d<snd d" using negative by (simp add: pair_grade_def)
 have positive: "0<snd d" using strict by arith
 have above: "\<exists>d\<in>biv_support(pbw_symbol P). 0<snd d"
   by (rule bexI[where x=d]) (fact positive d)+
 show ?thesis
   by (rule preliminary_axis_diagonal_first_positive_face[OF source pair member unique above])
qed

section \<open>Fourier Rectangle\<close>

lemma support_total_degree_bound:
 assumes e: "e\<in>biv_support(pbw_symbol P)"
 shows "fst e+snd e\<le>total_degree P"
 unfolding total_degree_def
 by (rule Max_ge) (simp, rule insertI2, rule imageI[OF e])

lemma support_totalDeg_mem_diagonal_leadingForm:
 fixes P::"complex poly_operator"
 assumes e: "e\<in>biv_support(pbw_symbol P)" and top: "fst e+snd e=total_degree P"
 shows "e\<in>biv_support(leading_form 1 1 P)"
proof -
 have bound: "rationalNewtonWeight 1 z\<le>rationalNewtonWeight 1 e"
   if z: "z\<in>biv_support(pbw_symbol P)" for z
 proof -
   have "fst z+snd z\<le>fst e+snd e" using support_total_degree_bound[OF z] top by simp
   then have "(of_nat(fst z+snd z)::rat) \<le> of_nat(fst e+snd e)" by simp
   then show ?thesis by (simp add: rationalNewtonWeight_def)
 qed
 show ?thesis
   by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma=1, OF zero_less_one]; simp only: of_int_1 divide_self[OF one_neq_zero]; rule conjI[OF e]; use bound in blast)
qed

lemma fourier_diagonal_face_unique:
 fixes P::"complex poly_operator" and a b::nat
 assumes P: "P\<in>weyl_algebra" and diagonal: "total_degree P=a+b" and positive: "0<a+b"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)"
 shows "(b,a)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)). e=(b,a))"
proof -
 let ?T="fourier_alg_hom P"
 let ?S="biv_support(pbw_symbol ?T)"
 have degree: "total_degree ?T=a+b" using totalDeg_fourier_eq[OF P] diagonal by simp
 have top_unique: "e=(b,a)" if e: "e\<in>?S" and top: "fst e+snd e=a+b" for e
 proof -
   obtain i j k::nat where original: "(i,j)\<in>biv_support(pbw_symbol P)"
     and ki: "k\<le>i" and kj: "k\<le>j" and eq: "e=(j-k,i-k)"
     using fourier_support_precursor[OF P e] by blast
   have contract: "j-k+(i-k)=a+b" using top eq by simp
   have bounded: "i+j\<le>a+b" using support_total_degree_bound[OF original] diagonal by simp
   have zero: "k=0" using ki kj bounded contract by arith
   have original_top: "i+j=total_degree P" using diagonal contract zero by simp
   have original_face: "(i,j)\<in>biv_support(leading_form 1 1 P)"
     by (rule support_totalDeg_mem_diagonal_leadingForm[OF original])
        (simp only: fst_conv snd_conv; rule original_top)
   have pair: "(i,j)=(a,b)" by (rule unique[OF original_face])
   show ?thesis using eq zero pair by auto
 qed
 have finite: "finite(insert 0 ((\<lambda>e. fst e+snd e) ` ?S))" by simp
 have maximum_member: "total_degree ?T\<in>insert 0 ((\<lambda>e. fst e+snd e) ` ?S)"
   unfolding total_degree_def by (rule Max_in) simp_all
 obtain e where e: "e\<in>?S" and top: "fst e+snd e=a+b"
   using maximum_member degree positive by auto
 have corner: "(b,a)\<in>?S" using top_unique[OF e top] e by simp
 have corner_face: "(b,a)\<in>biv_support(leading_form 1 1 ?T)"
   by (rule support_totalDeg_mem_diagonal_leadingForm[OF corner]) (simp add: degree add.commute)
 have each: "e=(b,a)" if face: "e\<in>biv_support(leading_form 1 1 ?T)" for e
 proof -
   have e: "e\<in>?S" and emax: "\<forall>z\<in>?S. rationalNewtonWeight 1 z\<le>rationalNewtonWeight 1 e"
     using iffD1[OF leadingForm_mem_iff_rational_slope[where P="?T" and rho=1 and sigma=1, OF zero_less_one] face]
     by (auto simp only: of_int_1 divide_self[OF one_neq_zero])
   have lower: "a+b\<le>fst e+snd e"
   proof -
     have rational: "rationalNewtonWeight 1 (b,a)\<le>rationalNewtonWeight 1 e"
       by (rule bspec[OF emax corner])
     have "(of_nat(b+a)::rat) \<le> of_nat(fst e+snd e)"
       using rational
         by (simp only: rationalNewtonWeight_def fst_conv snd_conv mult_1_left of_nat_add)
     then show ?thesis by (simp only: of_nat_le_iff add.commute)
   qed
   have upper: "fst e+snd e\<le>a+b" using support_total_degree_bound[OF e] degree by simp
   show ?thesis by (rule top_unique[OF e]) (use lower upper in arith)
 qed
 show ?thesis using corner_face each by blast
qed

lemma fourier_support_second_coord_le_of_first:
 fixes P::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra" and bound: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst e\<le>a"
 shows "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd e\<le>a"
proof (rule ballI)
 fix e assume e: "e\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
 obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)" and shape: "e=(j-k,i-k)"
   using fourier_support_precursor[OF P e] by blast
 show "snd e\<le>a" using bound[OF original] by (simp only: shape fst_conv snd_conv; arith)
qed

lemma fourier_support_first_coord_le_of_second:
 fixes P::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra" and bound: "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd e\<le>b"
 shows "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom P)). fst e\<le>b"
proof (rule ballI)
 fix e assume e: "e\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
 obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)" and shape: "e=(j-k,i-k)"
   using fourier_support_precursor[OF P e] by blast
 show "fst e\<le>b" using bound[OF original] by (simp only: shape fst_conv snd_conv; arith)
qed

lemma support_first_coord_le_of_fourier_second:
 fixes P::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra"
   and bound: "\<And>e. e\<in>biv_support(pbw_symbol(fourier_alg_hom P)) \<Longrightarrow> snd e\<le>a"
 shows "\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a"
proof -
 have P1: "fourier_alg_hom P\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P])
 have P2: "fourier_alg_hom(fourier_alg_hom P)\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P1])
 have P3: "fourier_alg_hom(fourier_alg_hom(fourier_alg_hom P))\<in>weyl_algebra"
   by (rule fourier_alg_hom_closed[OF P2])
 have b2: "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom P))). fst e\<le>a"
   by (rule fourier_support_first_coord_le_of_second[OF P1 bound])
 have b3: "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom P)))). snd e\<le>a"
   by (rule fourier_support_second_coord_le_of_first[OF P2]) (use b2 in blast)
 have b4:
   "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom P))))). fst e\<le>a"
   by (rule fourier_support_first_coord_le_of_second[OF P3]) (use b3 in blast)
 show ?thesis using b4 by (simp only: fourierAlgHom_fourth[OF P])
qed

lemma preliminary_companion_singleton_diagonal_subrectangular:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and diagonal: "total_degree P=a+b" and occupied: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)"
   and a: "0<a" and b: "0<b"
 shows "is_subrectangular_at P a b"
proof -
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have y: "\<forall>e\<in>biv_support(pbw_symbol P). snd e\<le>b"
   by (rule preliminary_companion_support_second_coord_le[OF source pair diagonal occupied unique b])
 have positive: "0<a+b" using a by simp
 have Fface: "(b,a)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
   and Funique: "\<And>e. e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P)) \<Longrightarrow> e=(b,a)"
   using fourier_diagonal_face_unique[OF P diagonal positive unique] by blast+
 have Fdegree: "total_degree(fourier_alg_hom P)=b+a"
   using totalDeg_fourier_eq[OF P] diagonal by (simp add: add.commute)
 have Fpair: "is_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
   by (rule isCounterexamplePair_fourier[OF pair])
 have Fy: "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd e\<le>a"
   by (rule preliminary_companion_support_second_coord_le[OF source Fpair Fdegree Fface Funique a])
 have x: "\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a"
   by (rule support_first_coord_le_of_fourier_second[OF P]) (use Fy in blast)
 have raw: "(a,b)\<in>biv_support(pbw_symbol P)" using occupied
   by (simp add: leading_form_def weighted_component_support)
 show ?thesis using raw x y by (simp add: is_subrectangular_at_def)
qed

section \<open>Fourier Boundary Support\<close>

lemma fourier_rightmost_column_boundary_bounds:
 fixes P::"complex poly_operator" and a b::nat
 assumes P: "P\<in>weyl_algebra"
 and hx: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d\<le>a"
 and hy: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d=a \<Longrightarrow> snd d\<le>b"
 shows "(\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d\<le>a) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d=a \<longrightarrow> fst d\<le>b)"
proof (rule conjI)
 show "\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d\<le>a"
   by (rule fourier_support_second_coord_le_of_first[OF P hx])
next
 show "\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d=a \<longrightarrow> fst d\<le>b"
 proof (intro ballI impI)
 fix d assume d: "d\<in>biv_support(pbw_symbol(fourier_alg_hom P))" and height: "snd d=a"
 obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)"
 and ki: "k\<le>i" and kj: "k\<le>j" and shape: "d=(j-k,i-k)"
   using fourier_support_precursor[OF P d] by blast
 have bound: "i\<le>a" using hx[OF original] by simp
 have equation: "i-k=a" using height by (simp only: shape snd_conv)
 have iz: "i=a" using equation bound ki by arith
 have kz: "k=0" using equation iz ki by arith
 have "j\<le>b" using hy[OF original] iz by simp
 then show "fst d\<le>b" by (simp add: shape iz kz)
 qed
qed

lemma fourier_attains_rightmost_column_height:
 fixes P::"complex poly_operator" and a b::nat
 assumes P: "P\<in>weyl_algebra" and positive: "0<a"
 and point: "(a,b)\<in>biv_support(pbw_symbol P)"
 and hx: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d\<le>a"
 shows "\<exists>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d=a"
proof (rule ccontr)
 assume absent: "\<not>(\<exists>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d=a)"
 have upper: "\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd d\<le>a"
   by (rule fourier_support_second_coord_le_of_first[OF P hx])
 have strict: "snd d\<le>a-1" if "d\<in>biv_support(pbw_symbol(fourier_alg_hom P))" for d
 proof -
  have bound: "snd d\<le>a" by (rule bspec[OF upper that])
  have unequal: "snd d\<noteq>a" using absent that by blast
  show ?thesis using bound unequal by arith
 qed
 have back_transport: "\<forall>d\<in>biv_support(pbw_symbol P). fst d\<le>a-1"
   by (rule support_first_coord_le_of_fourier_second[OF P strict])
 show False using back_transport point positive by (auto; arith)
qed

section \<open>Fourier Diagonal Endpoints\<close>

lemma diagonal_face_point_total_degree:
 fixes P::"complex poly_operator"
 assumes e: "e\<in>biv_support(leading_form 1 1 P)"
 shows "fst e+snd e=total_degree P"
proof -
 have raw: "e\<in>biv_support(pbw_symbol P)" and maximal:
   "\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight 1 d\<le>rationalNewtonWeight 1 e"
   using iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma=1, OF zero_less_one] e]
   by (auto simp only: of_int_1 divide_self[OF one_neq_zero])
 have bounded: "fst d+snd d\<le>fst e+snd e" if "d\<in>biv_support(pbw_symbol P)" for d
   proof -
   have rational: "rationalNewtonWeight 1 d\<le>rationalNewtonWeight 1 e"
     by (rule bspec[OF maximal that])
   have "(of_nat(fst d+snd d)::rat) \<le> of_nat(fst e+snd e)"
     using rational by (simp only: rationalNewtonWeight_def mult_1_left of_nat_add)
   then show ?thesis by (simp only: of_nat_le_iff)
 qed
 have upper: "total_degree P\<le>fst e+snd e"
   unfolding total_degree_def by (rule Max.boundedI) (use bounded in auto)
 have lower: "fst e+snd e\<le>total_degree P" by (rule support_total_degree_bound[OF raw])
 show ?thesis using upper lower by arith
qed

lemma fourier_diagonal_point_preimage:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and e: "e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
 shows "(snd e,fst e)\<in>biv_support(leading_form 1 1 P)"
proof -
 have raw: "e\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
   using e by (simp add: leading_form_def weighted_component_support)
 obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)" and ki: "k\<le>i" and kj: "k\<le>j"
   and eq: "e=(j-k,i-k)" using fourier_support_precursor[OF P raw] by blast
 have top: "fst e+snd e=total_degree P"
   using diagonal_face_point_total_degree[OF e] totalDeg_fourier_eq[OF P] by simp
 have upper: "i+j\<le>total_degree P" using support_total_degree_bound[OF original] by simp
 have zero: "k=0" using top upper ki kj by (simp only: eq fst_conv snd_conv; arith)
 have original_top: "fst(i,j)+snd(i,j)=total_degree P" using top by (simp add: eq zero add.commute)
 have face: "(i,j)\<in>biv_support(leading_form 1 1 P)"
   by (rule support_totalDeg_mem_diagonal_leadingForm[OF original original_top])
 show ?thesis using face by (simp add: eq zero)
qed

lemma fourier_diagonal_point_mem:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and e: "e\<in>biv_support(leading_form 1 1 P)"
 shows "(snd e,fst e)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
proof -
 let ?F="fourier_alg_hom"
 have P1: "?F P\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P])
 have P2: "?F(?F P)\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P1])
 have P3: "?F(?F(?F P))\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P2])
 have fourth: "e\<in>biv_support(leading_form 1 1 (?F(?F(?F(?F P)))))"
   by (simp only: fourierAlgHom_fourth[OF P]; rule e)
 have h3: "(snd e,fst e)\<in>biv_support(leading_form 1 1 (?F(?F(?F P))))"
   by (rule fourier_diagonal_point_preimage[OF P3 fourth])
 have h2: "(fst e,snd e)\<in>biv_support(leading_form 1 1 (?F(?F P)))"
   using fourier_diagonal_point_preimage[OF P2 h3] by simp
 show ?thesis by (rule fourier_diagonal_point_preimage[OF P1 h2, simplified])
qed

lemma preliminary_diagonal_first_point_x_bound:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and a: "0<a" and member: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and first: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> fst e\<le>a"
 shows "\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a"
proof -
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have Fpair: "is_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
   by (rule isCounterexamplePair_fourier[OF pair])
 have fm: "(b,a)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
   using fourier_diagonal_point_mem[OF P member] by simp
 have last: "snd e\<le>a" if "e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))" for e
   using first[OF fourier_diagonal_point_preimage[OF P that]] by simp
 have unit_bound: "(1::nat)\<le>1" by simp
 have fm_int: "(b,a)\<in>biv_support(leading_form 1 (int 1) (fourier_alg_hom P))"
   using fm by (simp only: of_nat_1)
 have last_int: "snd e\<le>a" if "e\<in>biv_support(leading_form 1 (int 1) (fourier_alg_hom P))" for e
   by (rule last) (use that in \<open>simp only: of_nat_1\<close>)
 have bound: "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom P)). snd e\<le>a"
   by (rule preliminary_positive_last_point_y_bound[where sigma=1 and a=b and b=a,
     OF source Fpair unit_bound fm_int last_int a])
 show ?thesis by (rule support_first_coord_le_of_fourier_second[OF P]) (use bound in blast)
qed

section \<open>Positive Singleton Case Dispatch\<close>

lemma preliminary_caseAlternative_of_negative_horizontal:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and terminal: "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> pair_grade e<0"
 shows "case_alternative P"
proof -
 obtain j rho s a b where rho: "0<rho" and s: "0<s" and direction: "is_direction (int rho) (-int s)"
   and face: "in_direction (int rho) (-int s) P"
   and a: "a\<in>biv_support(leading_form (int rho) (-int s) P)"
   and b: "b\<in>biv_support(leading_form (int rho) (-int s) P)"
   and positive: "0<pair_grade a" and negative: "pair_grade b<0"
   using counterexample_ordered_strict_crossing_of_terminal[OF source pair terminal] by blast
 have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have linearP: "poly_linear P" by (rule weyl_linear[OF carrier])
 have crossing: "strict_crossing (int rho) (-int s) P"
   using face a b positive negative by (simp add: strict_crossing_def; blast)
 have first: "0<int rho" using rho by simp
 have positive_sum: "0<int rho-int s" using direction by (simp add: is_direction_def)
 have sum: "-int rho< -int s" using positive_sum by arith
 have last: "-int s\<le>0" by simp
 have primitive: "gcd (nat(abs(int rho))) (nat(abs(-int s)))=1"
   using direction by (simp add: is_direction_def)
 show ?thesis using linearP first sum last primitive crossing by (auto simp: case_alternative_def)
qed

lemma preliminary_horizontal_negative_point_caseAlternative:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and negative: "\<exists>e\<in>biv_support(leading_form 1 0 P). pair_grade e<0"
 shows "case_alternative P"
proof -
 obtain e where e: "e\<in>biv_support(leading_form 1 0 P)" and eneg: "pair_grade e<0"
   using negative by blast
 show ?thesis
 proof (cases "\<exists>f\<in>biv_support(leading_form 1 0 P). 0<pair_grade f")
   case True
   obtain f where f: "f\<in>biv_support(leading_form 1 0 P)" and fpos: "0<pair_grade f"
     using True by blast
   have neq: "f\<noteq>e" using eneg fpos by auto
   have subset: "{f,e}\<subseteq>biv_support(leading_form 1 0 P)" using f e by blast
   have lower: "2\<le>card(biv_support(leading_form 1 0 P))"
     using card_mono[OF finite_biv_support subset] neq by simp
   have face: "in_direction 1 0 P" using lower by (simp add: in_direction_def)
   have crossing: "strict_crossing 1 0 P" using face f e fpos eneg
     by (simp add: strict_crossing_def; blast)
   have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
   have linearP: "poly_linear P" by (rule weyl_linear[OF carrier])
   show ?thesis using crossing linearP by (auto simp: case_alternative_def)
 next
   case False
   have nonpositive: "pair_grade f\<le>0" if "f\<in>biv_support(leading_form 1 0 P)" for f
     using False that by auto
   have terminal: "pair_grade f<0" if "f\<in>biv_support(leading_form 1 0 P)" for f
     by (rule preliminary_horizontal_nonpositive_is_negative[OF source pair nonpositive that])
   show ?thesis
     by (rule preliminary_caseAlternative_of_negative_horizontal[OF source pair terminal])
 qed
qed

lemma preliminary_subrectangular_original_caseAlternative:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rectangle: "is_subrectangular_at P a b" and order: "a<b"
 shows "case_alternative P"
proof -
 have point: "(a,b)\<in>biv_support(leading_form 1 0 P)"
   by (rule subrectangular_corner_mem_horizontal[OF rectangle])
 have grade: "pair_grade(a,b)<0" using order by (simp add: pair_grade_def)
 show ?thesis
   by (rule preliminary_horizontal_negative_point_caseAlternative[OF source pair])
      (use point grade in blast)
qed

lemma subrectangular_fourier_support_bounds:
 fixes P::"complex poly_operator" and a b::nat
 assumes carrier: "P\<in>weyl_algebra" and rectangle: "is_subrectangular_at P a b"
 shows "\<forall>e\<in>biv_support(pbw_symbol(fourier_alg_hom P)). fst e\<le>b \<and> snd e\<le>a"
proof (rule ballI)
 fix e assume e: "e\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
 obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)" and eq: "e=(j-k,i-k)"
   using fourier_support_precursor[OF carrier e] by blast
 have all_bounds: "\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a \<and> snd e\<le>b"
   by (rule conjunct2[OF rectangle[unfolded is_subrectangular_at_def]])
 have bounds: "i\<le>a \<and> j\<le>b"
   using bspec[OF all_bounds original] by (simp only: fst_conv snd_conv)
 show "fst e\<le>b \<and> snd e\<le>a" using bounds by (simp only: eq fst_conv snd_conv; arith)
qed

lemma subrectangular_fourier_at:
 fixes P::"complex poly_operator" and a b::nat
 assumes carrier: "P\<in>weyl_algebra" and rectangle: "is_subrectangular_at P a b" and positive: "0<a+b"
 shows "is_subrectangular_at (fourier_alg_hom P) b a"
proof -
 have point: "(a,b)\<in>biv_support(pbw_symbol P)" and bounds:
   "\<And>e. e\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
   using rectangle by (auto simp: is_subrectangular_at_def)
 have upper: "n\<le>a+b" if member: "n\<in>insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P))" for n
 proof (cases "n=0")
  case True then show ?thesis by simp
 next
  case False
  have image_member: "n\<in>(\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P)" using member False by auto
  obtain e where e: "e\<in>biv_support(pbw_symbol P)" and eq: "n=fst e+snd e"
   by (rule imageE[OF image_member]) (metis)
  have bound_e: "fst e\<le>a \<and> snd e\<le>b" by (rule bounds[OF e])
  show ?thesis using bound_e by (simp only: eq; arith)
 qed
 have member: "a+b\<in>insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P))"
   using imageI[OF point, where f="\<lambda>e. fst e+snd e"] by simp
 have maximum: "Max(insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P)))=a+b"
 proof (rule Max_eqI)
  show "finite(insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P)))" by simp
  show "y\<le>a+b" if "y\<in>insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P))" for y
    by (rule upper[OF that])
  show "a+b\<in>insert 0 ((\<lambda>e. fst e+snd e) ` biv_support(pbw_symbol P))" by (rule member)
 qed
 have diagonal: "total_degree P=a+b" by (simp only: total_degree_def; rule maximum)
 have unique: "e=(a,b)" if "e\<in>biv_support(leading_form 1 1 P)" for e
   using subrectangular_diagonal_face_unique[OF rectangle] that by blast
 have Fourier_point: "(b,a)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
   using fourier_diagonal_face_unique[OF carrier diagonal positive unique] by blast
 have raw: "(b,a)\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
   using Fourier_point by (simp add: leading_form_def weighted_component_support)
 show ?thesis using raw subrectangular_fourier_support_bounds[OF carrier rectangle]
   by (simp add: is_subrectangular_at_def)
qed

lemma preliminary_subrectangular_original_caseSplit:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and rectangle: "is_subrectangular_at P a b" and positive: "0<a+b"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof -
 have unequal: "a\<noteq>b"
   by (rule counterexample_subrectangular_corner_not_diagonal[OF source pair rectangle positive])
 show ?thesis
 proof (cases "a<b")
   case True
   show ?thesis
     using preliminary_subrectangular_original_caseAlternative[OF source pair rectangle True]
       by blast
 next
   case False
   have order: "b<a" using unequal False by arith
   have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
   have Fourier_rectangle: "is_subrectangular_at (fourier_alg_hom P) b a"
     by (rule subrectangular_fourier_at[OF carrier rectangle positive])
   have Fourier_pair: "is_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
     by (rule isCounterexamplePair_fourier[OF pair])
   show ?thesis
     using preliminary_subrectangular_original_caseAlternative[OF source Fourier_pair Fourier_rectangle order]
       by blast
 qed
qed

lemma preliminary_positive_singleton_diagonal_caseSplit:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and degree: "total_degree P=a+b" and point: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and unique: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> e=(a,b)" and a: "0<a" and b: "0<b"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof -
 have rectangle: "is_subrectangular_at P a b"
   by (rule preliminary_companion_singleton_diagonal_subrectangular[OF source pair degree point unique a b])
 have positive: "0<a+b" using a by simp
 show ?thesis
   by (rule preliminary_subrectangular_original_caseSplit[OF source pair rectangle positive])
qed

section \<open>Fourier Boundary Occupancy\<close>

lemma fourier_highest_row_boundary_bounds:
 fixes P::"complex poly_operator" and a b::nat
 assumes P: "P\<in>weyl_algebra"
 and hy: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d\<le>a"
 and hx: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> snd d=a \<Longrightarrow> fst d\<le>b"
 shows "(\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). fst d\<le>a) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). fst d=a \<longrightarrow> snd d\<le>b)"
proof (rule conjI)
 show "\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). fst d\<le>a"
   by (rule fourier_support_first_coord_le_of_second[OF P hy])
next
 show "\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom P)). fst d=a \<longrightarrow> snd d\<le>b"
 proof (intro ballI impI)
 fix d assume d: "d\<in>biv_support(pbw_symbol(fourier_alg_hom P))" and width: "fst d=a"
 obtain i j k where original: "(i,j)\<in>biv_support(pbw_symbol P)"
 and ki: "k\<le>i" and kj: "k\<le>j" and shape: "d=(j-k,i-k)"
   using fourier_support_precursor[OF P d] by blast
 have bound: "j\<le>a" using hy[OF original] by simp
 have equation: "j-k=a" using width by (simp only: shape fst_conv)
 have jz: "j=a" using equation bound kj by arith
 have kz: "k=0" using equation jz kj by arith
 have "i\<le>b" using hx[OF original] jz by simp
 then show "snd d\<le>b" by (simp add: shape jz kz)
 qed
qed

lemma fourier_rightmost_column_endpoint_mem:
 fixes P::"complex poly_operator" and a b::nat
 assumes P: "P\<in>weyl_algebra" and positive: "0<a"
 and point: "(a,b)\<in>biv_support(pbw_symbol P)"
 and hx: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d\<le>a"
 and hy: "\<And>d. d\<in>biv_support(pbw_symbol P) \<Longrightarrow> fst d=a \<Longrightarrow> snd d\<le>b"
 shows "(b,a)\<in>biv_support(pbw_symbol(fourier_alg_hom P))"
proof (rule ccontr)
 let ?T="fourier_alg_hom P"
 assume absent: "(b,a)\<notin>biv_support(pbw_symbol ?T)"
 have bounds: "(\<forall>d\<in>biv_support(pbw_symbol ?T). snd d\<le>a) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol ?T). snd d=a \<longrightarrow> fst d\<le>b)"
   by (rule fourier_rightmost_column_boundary_bounds[OF P hx hy])
 show False
 proof (cases "b=0")
   case True
   obtain d where d: "d\<in>biv_support(pbw_symbol ?T)" and height: "snd d=a"
     using fourier_attains_rightmost_column_height[OF P positive point hx] by blast
   have "d=(b,a)" using bounds d height True by (auto simp: prod_eq_iff)
   then show False using absent d by simp
 next
   case False
   have strict: "fst d\<le>b-1" if d: "d\<in>biv_support(pbw_symbol ?T)" and height: "snd d=a" for d
   proof -
     have bound: "fst d\<le>b" using bounds d height by blast
     have "fst d\<noteq>b" using absent d height by (auto simp: prod_eq_iff)
     then show ?thesis using bound by arith
   qed
   have T: "?T\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF P])
   have T2: "fourier_alg_hom ?T\<in>weyl_algebra" by (rule fourier_alg_hom_closed[OF T])
   have T3: "fourier_alg_hom(fourier_alg_hom ?T)\<in>weyl_algebra"
     by (rule fourier_alg_hom_closed[OF T2])
   have b2: "(\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom ?T)). fst d\<le>a) \<and>
     (\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom ?T)). fst d=a \<longrightarrow> snd d\<le>b-1)"
     by (rule fourier_highest_row_boundary_bounds[OF T _ strict]) (use bounds in blast)
   have b3: "(\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom ?T))). snd d\<le>a) \<and>
     (\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom ?T))). snd d=a \<longrightarrow> fst d\<le>b-1)"
     by (rule fourier_rightmost_column_boundary_bounds[OF T2]) (use b2 in blast)+
   have b4: "(\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom ?T)))). fst d\<le>a) \<and>
     (\<forall>d\<in>biv_support(pbw_symbol(fourier_alg_hom(fourier_alg_hom(fourier_alg_hom ?T)))). fst d=a \<longrightarrow> snd d\<le>b-1)"
     by (rule fourier_highest_row_boundary_bounds[OF T3]) (use b3 in blast)+
   have back_transport: "\<forall>d\<in>biv_support(pbw_symbol P). fst d=a \<longrightarrow> snd d\<le>b-1"
     using b4 by (simp only: fourierAlgHom_fourth[OF P]; blast)
   show False using back_transport point False by (auto; arith)
 qed
qed

end
