theory Companion_Endpoint_Geometry
  imports Poisson_Bracket_Structure Weyl_Symbol_Contractions
    GGV_Companion_Theory
begin

text \<open>Companion bases, homogeneous endpoint arithmetic, occupied endpoints, nonmonomial
companions, endpoint properness, and primitive polynomial corners.\<close>

section \<open>Companion Base\<close>

lemma poisson_support_x_lower:
 fixes R F::"complex bivariate" and a b::nat
 assumes R: "\<And>d. d\<in>biv_support R \<Longrightarrow> a\<le>fst d"
 and F: "\<And>d. d\<in>biv_support F \<Longrightarrow> b\<le>fst d"
 and e: "e\<in>biv_support(biv_poisson R F)"
 shows "a+b\<le>fst e+1"
proof -
 have Rb: "pair_weight (-1) 0 d\<le> -int a" if "d\<in>biv_support R" for d
   using R[OF that] by (simp add: pair_weight_def)
 have Fb: "pair_weight (-1) 0 d\<le> -int b" if "d\<in>biv_support F" for d
   using F[OF that] by (simp add: pair_weight_def)
 have bound: "pair_weight (-1) 0 e\<le> -int a+(-int b)-((-1)+0)"
   by (rule poisson_support_weight_le[OF Rb Fb e])
 show ?thesis using bound by (simp add: pair_weight_def; arith)
qed

lemma poisson_companion_has_small_x:
 fixes R F::"complex bivariate"
 assumes R: "R\<noteq>0" and companion: "biv_poisson R F=R"
 shows "\<exists>d\<in>biv_support F. fst d\<le>1"
proof (rule ccontr)
 assume no: "\<not>(\<exists>d\<in>biv_support F. fst d\<le>1)"
 have Fb: "2\<le>fst d" if "d\<in>biv_support F" for d using no that by auto
 have nonempty: "biv_support R\<noteq>{}" using R by simp
 have minimum: "Min(fst ` biv_support R)\<in>fst ` biv_support R"
   by (rule Min_in) (use nonempty in auto)
 obtain e where e: "e\<in>biv_support R" and min: "fst e=Min(fst ` biv_support R)" using minimum by auto
 have Rb: "fst e\<le>fst d" if "d\<in>biv_support R" for d
   unfolding min by (rule Min_le) (use that in auto)
 have eb: "e\<in>biv_support(biv_poisson R F)" using e companion by simp
 have "fst e+2\<le>fst e+1" by (rule poisson_support_x_lower[OF Rb Fb eb])
 then show False by arith
qed

lemma homogeneous_companion_base_mem:
 fixes R F::"complex bivariate" and rho s::nat
 assumes s: "0<s" and direction: "s<rho" and R: "R\<noteq>0"
 and Fhom: "\<And>d. d\<in>biv_support F \<Longrightarrow> pair_weight (int rho) (-int s) d=int rho-int s"
 and companion: "biv_poisson R F=R"
 shows "(1,1)\<in>biv_support F"
proof -
 obtain d where d: "d\<in>biv_support F" and small: "fst d\<le>1"
   using poisson_companion_has_small_x[OF R companion] by blast
 have weight: "int rho*int(fst d)-int s*int(snd d)=int rho-int s"
   using Fhom[OF d] by (simp add: pair_weight_def mult.commute)
 have x: "fst d=1"
 proof -
   have nonzero: "fst d\<noteq>0"
   proof
     assume zero: "fst d=0"
     have nonnegative: "0\<le>int s*int(snd d)" by simp
     show False using weight nonnegative direction by (simp add: zero; arith)
   qed
   show ?thesis using small nonzero by arith
 qed
 have product: "int s*int(snd d)=int s*1" using weight by (simp add: x; arith)
 have y: "snd d=1" using product s by simp
 have eq: "d=(1,1)" using x y by (simp add: prod_eq_iff)
 show ?thesis using d eq by simp
qed

section \<open>Homogeneous Endpoint Arithmetic\<close>

lemma homogeneous_endpoints_weight_equation:
 fixes R::"complex bivariate" and rho s u v r t::nat and degree::int
 assumes homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
 shows "rho*u+s*t=rho*r+s*v"
proof -
 have eq: "int(rho*u+s*t)=int(rho*r+s*v)"
   using homogeneous[OF endpt] homogeneous[OF start]
     by (simp only: pair_weight_def fst_conv snd_conv of_nat_add of_nat_mult mult_minus_right
         mult.commute; linarith)
 show ?thesis using eq by (simp only: of_nat_eq_iff)
qed

lemma homogeneous_max_x_unique:
 fixes R::"complex bivariate" and rho s u v::nat and degree::int
 assumes s: "0<s"
 and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and endpt: "(u,v)\<in>biv_support R" and d: "d\<in>biv_support R" and x: "fst d=u"
 shows "d=(u,v)"
proof -
 have product: "int s*int(snd d)=int s*int v"
   using homogeneous[OF endpt] homogeneous[OF d]
     by (simp only: pair_weight_def fst_conv snd_conv x mult_minus_right mult.commute; linarith)
 have y: "snd d=v" using product s by simp
 show ?thesis using x y by (simp add: prod_eq_iff)
qed

lemma homogeneous_companion_end_x_ge_two:
 fixes F::"complex bivariate" and rho s f1::nat and degree::int
 assumes s: "0<s" and direction: "is_direction (int rho) (-int s)"
 and homogeneous: "\<And>d. d\<in>biv_support F \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and base: "(1,1)\<in>biv_support F"
 and max: "\<And>d. d\<in>biv_support F \<Longrightarrow> fst d\<le>f1"
 and nonmonomial: "1<card(biv_support F)"
 shows "2\<le>f1"
proof (rule ccontr)
 assume no: "\<not>2\<le>f1"
 have bound: "fst d\<le>1" if "d\<in>biv_support F" for d using max[OF that] no by arith
 have degree: "degree=int rho-int s" using homogeneous[OF base] by (simp add: pair_weight_def)
 have unique: "d=(1,1)" if d: "d\<in>biv_support F" for d
 proof -
   have weight: "int rho*int(fst d)-int s*int(snd d)=int rho-int s"
     using homogeneous[OF d] by (simp add: pair_weight_def degree mult.commute)
   have x: "fst d=1"
   proof -
     have nonzero: "fst d\<noteq>0"
     proof
       assume zero: "fst d=0"
       have product: "0\<le>int s*int(snd d)" by simp
       show False using weight product direction by (simp add: zero is_direction_def; arith)
     qed
     show ?thesis using bound[OF d] nonzero by arith
   qed
   have product: "int s*int(snd d)=int s*1" using weight by (simp add: x; arith)
   have y: "snd d=1" using product s by simp
   show ?thesis using x y by (simp add: prod_eq_iff)
 qed
 have subset: "biv_support F\<subseteq>{(1,1)}" using unique by blast
 have card: "card(biv_support F)\<le>1" using card_mono[OF _ subset] by simp
 show False using card nonmonomial by arith
qed

lemma homogeneous_companion_end_proportional:
 fixes R F::"complex bivariate" and rho s u v f1 f2::nat and degree degreeF::int
 assumes s: "0<s" and f1: "2\<le>f1"
 and Rhom: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and Fhom: "\<And>d. d\<in>biv_support F \<Longrightarrow> pair_weight (int rho) (-int s) d=degreeF"
 and Rend: "(u,v)\<in>biv_support R" and Fend: "(f1,f2)\<in>biv_support F"
 and Rmax: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 and Fmax: "\<And>d. d\<in>biv_support F \<Longrightarrow> fst d\<le>f1"
 and companion: "biv_poisson R F=R"
 shows "f1*v=f2*u"
proof -
 have weight: "pair_weight 1 0 d=int(fst d)" for d by (simp add: pair_weight_def)
 have topR: "weighted_component 1 0 (int u+int f1-1) R=0"
 proof (rule biv_eqI)
   fix i j
   have zero: "pair_weight 1 0 (i,j)=int u+int f1-1 \<Longrightarrow> biv_coeff R i j=0"
   proof -
     assume w: "pair_weight 1 0 (i,j)=int u+int f1-1"
     show "biv_coeff R i j=0"
     proof (rule ccontr)
       assume "biv_coeff R i j\<noteq>0"
       then have member: "(i,j)\<in>biv_support R" by (simp add: biv_support_def)
       have "i\<le>u" using Rmax[OF member] by simp
       then show False using w f1 by (simp add: weight; arith)
     qed
   qed
   show "biv_coeff(weighted_component 1 0 (int u+int f1-1) R) i j=biv_coeff 0 i j"
     using zero by (simp add: weighted_component_coeff)
 qed
 have top:
   "weighted_component 1 0 (pair_weight 1 0 (u,v)+pair_weight 1 0 (f1,f2)-(1+0)) (biv_poisson R F)=0"
   by (simp add: companion weight topR)
 have Rmaxw: "pair_weight 1 0 d\<le>pair_weight 1 0 (u,v)" if "d\<in>biv_support R" for d
   using Rmax[OF that] by (simp add: weight)
 have Fmaxw: "pair_weight 1 0 d\<le>pair_weight 1 0 (f1,f2)" if "d\<in>biv_support F" for d
   using Fmax[OF that] by (simp add: weight)
 have Ru: "d=(u,v)" if "d\<in>biv_support R" and "pair_weight 1 0 d=pair_weight 1 0 (u,v)" for d
 proof -
   have x: "fst d=u" using that(2) by (simp add: weight)
   show ?thesis
     by (rule homogeneous_max_x_unique[where R=R and rho=rho and s=s and u=u and v=v and d=d and degree=degree, OF s Rhom Rend that(1) x])
 qed
 have Fu: "d=(f1,f2)" if "d\<in>biv_support F" and "pair_weight 1 0 d=pair_weight 1 0 (f1,f2)" for d
 proof -
   have x: "fst d=f1" using that(2) by (simp add: weight)
   show ?thesis
     by (rule homogeneous_max_x_unique[where R=F and rho=rho and s=s and u=f1 and v=f2 and d=d and degree=degreeF, OF s Fhom Fend that(1) x])
 qed
 have det: "(of_nat v::complex)* of_nat f1- of_nat u* of_nat f2=0"
   using poisson_unique_maximizers_collinear_of_top_zero[where p=R and q=F and rho=1 and sigma=0 and d="(u,v)" and e="(f1,f2)", OF top Rend Fend Rmaxw Fmaxw Ru Fu]
   by (simp only: fst_conv snd_conv)
 have multiplied: "(of_nat v::complex)*of_nat f1=of_nat u*of_nat f2"
   using det by Groebner_Basis.algebra
 have cast: "(of_nat(v*f1)::complex)= of_nat(u*f2)" using multiplied by (simp only: of_nat_mult)
 have eq: "v*f1=u*f2" using cast by (simp only: of_nat_eq_iff)
 show ?thesis using eq by (simp add: mult.commute)
qed

section \<open>Homogeneous Power Endpoints\<close>

lemma corner_biv_monom_power:
 "(biv_monom c i j)^m=biv_monom (c^m) (m*i) (m*j)" for c::complex
 by (induction m) (simp_all add: biv_monom_def monom_0 mult_monom one_pCons algebra_simps)

lemma corner_support_weight_power:
 fixes R::"complex bivariate" and rho sigma degree::int
 assumes bound: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight rho sigma d\<le>degree"
 shows "\<And>d. d\<in>biv_support(R^m) \<Longrightarrow> pair_weight rho sigma d\<le>int m*degree"
proof (induction m)
 case 0
 have one: "(1::complex bivariate)=biv_monom 1 0 0"
   by (simp add: biv_monom_def monom_0 one_pCons)
 have singleton: "biv_support (1::complex bivariate)={(0,0)}"
   by (simp only: one) (auto simp: biv_support_def prod_eq_iff)
 show ?case using 0 by (auto simp: singleton pair_weight_def) 
next
 case (Suc m)
 have inequality: "pair_weight rho sigma d\<le>degree+int m*degree"
   if "d\<in>biv_support(R*(R^m))" for d
   by (rule biv_support_weight_product[OF bound Suc.IH that])
 have member: "d\<in>biv_support(R*(R^m))" using Suc.prems by (simp only: power_Suc)
 show ?case using inequality[OF member] by (simp add: algebra_simps)
qed

lemma corner_weighted_component_power_top:
 fixes R::"complex bivariate" and rho sigma degree::int
 assumes bound: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight rho sigma d\<le>degree"
 shows "weighted_component rho sigma (int m*degree) (R^m)=(weighted_component rho sigma degree R)^m"
proof (induction m)
 case 0
 have one: "(1::complex bivariate)=biv_monom 1 0 0"
   by (simp add: biv_monom_def monom_0 one_pCons)
 have singleton: "biv_support (1::complex bivariate)={(0,0)}"
   by (simp only: one) (auto simp: biv_support_def prod_eq_iff)
 have component: "weighted_component rho sigma 0 (1::complex bivariate)=1"
   by (simp only: one weighted_component_monom; simp add: pair_weight_def)
 show ?case by (simp add: component)
next
 case (Suc m)
 have Rpower: "pair_weight rho sigma d\<le>int m*degree" if "d\<in>biv_support(R^m)" for d
   by (rule corner_support_weight_power[OF bound that])
 have product: "weighted_component rho sigma (degree+int m*degree) (R*R^m)=
   weighted_component rho sigma degree R * weighted_component rho sigma (int m*degree) (R^m)"
   by (rule weighted_component_product_of_bounds[OF bound Rpower])
 have exponent: "int(Suc m)*degree=degree+int m*degree" by (simp add: algebra_simps)
 show ?case by (simp only: exponent power_Suc product Suc.IH)
qed

lemma corner_unique_top_power_endpoint:
 fixes R::"complex bivariate" and rho sigma::int
 assumes d: "d\<in>biv_support R"
 and bound: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x\<le>pair_weight rho sigma d"
 and unique: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight rho sigma x=pair_weight rho sigma d \<Longrightarrow> x=d"
 shows "(m*fst d,m*snd d)\<in>biv_support(R^m)"
proof -
 have component: "weighted_component rho sigma (pair_weight rho sigma d) R=
   biv_monom(biv_coeff R (fst d)(snd d))(fst d)(snd d)"
   by (rule endpoint_unique_top_component[OF d unique])
 have power: "weighted_component rho sigma (int m*pair_weight rho sigma d) (R^m)=
   biv_monom((biv_coeff R (fst d)(snd d))^m)(m*fst d)(m*snd d)"
   by (simp only: corner_weighted_component_power_top[OF bound] component corner_biv_monom_power)
 have nonzero: "biv_coeff R (fst d)(snd d)\<noteq>0" using d by (simp add: biv_support_def)
 have target:
   "biv_coeff(weighted_component rho sigma (int m*pair_weight rho sigma d) (R^m)) (m*fst d)(m*snd d)\<noteq>0"
   using nonzero by (simp add: power)
 have raw: "biv_coeff(R^m) (m*fst d)(m*snd d)\<noteq>0"
   using target by (auto simp: weighted_component_coeff split: if_splits)
 show ?thesis using raw by (simp add: biv_support_def)
qed

lemma homogeneous_power_max_x_endpoint:
 fixes R::"complex bivariate" and rho s m u v::nat and degree::int
 assumes R: "R\<noteq>0" and s: "0<s"
 and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and point: "(u,v)\<in>biv_support R"
 and max: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 shows "(m*u,m*v)\<in>biv_support(R^m)"
proof -
 have bound: "pair_weight 1 0 d\<le>pair_weight 1 0 (u,v)" if "d\<in>biv_support R" for d
   using max[OF that] by (simp add: pair_weight_def)
 have unique: "d=(u,v)"
   if d: "d\<in>biv_support R" and w: "pair_weight 1 0 d=pair_weight 1 0 (u,v)" for d
 proof -
   have x: "fst d=u" using w by (simp add: pair_weight_def)
   show ?thesis
     by (rule homogeneous_max_x_unique[where R=R and rho=rho and s=s and u=u and v=v and d=d and degree=degree, OF s homogeneous point d x])
 qed
 show ?thesis
   using corner_unique_top_power_endpoint[where R=R and rho=1 and sigma=0 and d="(u,v)" and m=m, OF point bound unique]
   by (simp only: fst_conv snd_conv)
qed

lemma homogeneous_power_min_x_endpoint:
 fixes R::"complex bivariate" and rho s m u v::nat and degree::int
 assumes R: "R\<noteq>0" and s: "0<s"
 and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and point: "(u,v)\<in>biv_support R"
 and min: "\<And>d. d\<in>biv_support R \<Longrightarrow> u\<le>fst d"
 shows "(m*u,m*v)\<in>biv_support(R^m)"
proof -
 have bound: "pair_weight (-1) 0 d\<le>pair_weight (-1) 0 (u,v)" if "d\<in>biv_support R" for d
   using min[OF that] by (simp add: pair_weight_def)
 have unique: "d=(u,v)"
   if d: "d\<in>biv_support R" and w: "pair_weight (-1) 0 d=pair_weight (-1) 0 (u,v)" for d
 proof -
   have x: "fst d=u" using w by (simp add: pair_weight_def)
   show ?thesis
     by (rule homogeneous_max_x_unique[where R=R and rho=rho and s=s and u=u and v=v and d=d and degree=degree, OF s homogeneous point d x])
 qed
 show ?thesis
   using corner_unique_top_power_endpoint[where R=R and rho="-1" and sigma=0 and d="(u,v)" and m=m, OF point bound unique]
   by (simp only: fst_conv snd_conv)
qed

lemma homogeneous_power_max_x_bound:
 fixes R::"complex bivariate" and m u::nat
 assumes R: "R\<noteq>0" and max: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 shows "\<And>d. d\<in>biv_support(R^m) \<Longrightarrow> fst d\<le>m*u"
proof -
 have bound: "pair_weight 1 0 d\<le>int u" if "d\<in>biv_support R" for d
   using max[OF that] by (simp add: pair_weight_def)
 fix d assume d: "d\<in>biv_support(R^m)"
 have weighted: "pair_weight 1 0 d\<le>int m*int u"
   by (rule corner_support_weight_power[where R=R and m=m, OF bound d])
 have integer_bound: "int(fst d)\<le>int m*int u"
   using weighted by (simp only: pair_weight_def mult_1_right mult_0_right add_0_right)
 have cast_product: "int m*int u=int(m*u)" by simp
 have "int(fst d)\<le>int(m*u)" using integer_bound by (simp only: cast_product)
 then show "fst d\<le>m*u" by (simp only: of_nat_le_iff)
qed

lemma homogeneous_power_min_x_bound:
 fixes R::"complex bivariate" and m u::nat
 assumes R: "R\<noteq>0" and min: "\<And>d. d\<in>biv_support R \<Longrightarrow> u\<le>fst d"
 shows "\<And>d. d\<in>biv_support(R^m) \<Longrightarrow> m*u\<le>fst d"
proof -
 have bound: "pair_weight (-1) 0 d\<le> -int u" if "d\<in>biv_support R" for d
   using min[OF that] by (simp add: pair_weight_def)
 fix d assume d: "d\<in>biv_support(R^m)"
 have weighted: "pair_weight (-1) 0 d\<le>int m*(-int u)"
   by (rule corner_support_weight_power[where R=R and m=m, OF bound d])
 have integer_bound: "int m*int u\<le>int(fst d)"
   using weighted by (simp add: pair_weight_def)
 have cast_product: "int m*int u=int(m*u)" by simp
 have "int(m*u)\<le>int(fst d)" using integer_bound by (simp only: cast_product)
 then show "m*u\<le>fst d" by (simp only: of_nat_le_iff)
qed

lemma homogeneous_power_endpoint_pair:
 fixes R::"complex bivariate" and rho s m u v r t::nat and degree::int
 assumes R: "R\<noteq>0" and s: "0<s"
 and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
 and max: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 and min: "\<And>d. d\<in>biv_support R \<Longrightarrow> r\<le>fst d"
 shows "(m*u,m*v)\<in>biv_support(R^m) \<and> (m*r,m*t)\<in>biv_support(R^m) \<and>
 (\<forall>d\<in>biv_support(R^m). fst d\<le>m*u) \<and> (\<forall>d\<in>biv_support(R^m). m*r\<le>fst d)"
 using homogeneous_power_max_x_endpoint[OF R s homogeneous endpt max]
   homogeneous_power_min_x_endpoint[OF R s homogeneous start min]
   homogeneous_power_max_x_bound[OF R max] homogeneous_power_min_x_bound[OF R min] by blast

lemma leadingFace_power_endpoint_pair:
 fixes P::"complex poly_operator" and R::"complex bivariate"
   and mu::complex and rho s m u v r t::nat and degree::int
 assumes P: "P\<in>weyl_algebra" and R: "R\<noteq>0" and mu: "mu\<noteq>0" and s: "0<s"
 and homogeneous: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
 and max: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 and min: "\<And>d. d\<in>biv_support R \<Longrightarrow> r\<le>fst d"
 and face: "leading_form (int rho) (-int s) P=smult [:mu:] (R^m)"
 shows "(m*u,m*v)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (m*r,m*t)\<in>biv_support(leading_form (int rho) (-int s) P) \<and>
 (\<forall>d\<in>biv_support(leading_form (int rho) (-int s) P). fst d\<le>m*u) \<and>
 (\<forall>d\<in>biv_support(leading_form (int rho) (-int s) P). m*r\<le>fst d)"
proof -
 have support: "biv_support(leading_form (int rho) (-int s) P)=biv_support(R^m)"
   using mu by (auto simp: face biv_support_def biv_coeff_def)
 show ?thesis
   using homogeneous_power_endpoint_pair[where R=R and rho=rho and s=s and m=m and u=u and v=v and r=r and t=t and degree=degree, OF R s homogeneous endpt start max min]
   by (simp only: support) blast
qed

section \<open>Common Root Occupied Endpoints\<close>

text \<open>Occupied endpoints for homogeneous companion pairs sharing a common cut root.\<close>

lemma negative_homogeneous_x_le_of_y_le:
 fixes R::"complex bivariate" and rho s::nat and w::int
 assumes rho: "0<rho" and s: "0<s"
   and homogeneous: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) x=w"
   and e: "e\<in>biv_support R" and f: "f\<in>biv_support R"
   and y: "snd e\<le>snd f"
 shows "fst e\<le>fst f"
proof -
 have weights: "int rho*(int(fst e)-int(fst f))=
   int s*(int(snd e)-int(snd f))"
   using homogeneous[OF e] homogeneous[OF f] by (simp add: pair_weight_def algebra_simps)
 have nonpositive: "int s*(int(snd e)-int(snd f))\<le>0"
   using y by (intro mult_nonneg_nonpos) simp_all
 show ?thesis
 proof (rule ccontr)
   assume "\<not>fst e\<le>fst f"
   then have difference: "0<int(fst e)-int(fst f)" by simp
   have product: "0<int rho*(int(fst e)-int(fst f))"
     by (rule mult_pos_pos) (use rho in simp, rule difference)
   show False using product weights nonpositive by linarith
 qed
qed

lemma negative_face_power_inherits_occupied_endpoints:
 fixes P::"complex poly_operator" and R::"complex bivariate" and nu::complex
   and rho s m::nat and w::int
 assumes P: "P\<in>weyl_algebra" and rho: "0<rho" and s: "0<s"
   and R: "R\<noteq>0" and nu: "nu\<noteq>0"
   and homogeneous: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) x=w"
   and face: "leading_form (int rho) (-int s) P=smult [:nu:] (R^m)"
   and e: "e\<in>biv_support(leading_form (int rho) (-int s) P)"
   and f: "f\<in>biv_support(leading_form (int rho) (-int s) P)"
   and emin: "\<And>x. x\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd e\<le>snd x"
   and fmax: "\<And>x. x\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd x\<le>snd f"
 shows "\<exists>u v r t::nat. (u,v)\<in>biv_support R \<and> (r,t)\<in>biv_support R \<and>
 (\<forall>x\<in>biv_support R. fst x\<le>u) \<and> (\<forall>x\<in>biv_support R. r\<le>fst x) \<and>
 e=(m*r,m*t) \<and> f=(m*u,m*v)"
proof -
 let ?S="biv_support R"
 have nonempty: "?S\<noteq>{}" using R by simp
 have max_member: "Max(fst ` ?S)\<in>fst ` ?S" by (rule Max_in) (use nonempty in auto)
 have min_member: "Min(fst ` ?S)\<in>fst ` ?S" by (rule Min_in) (use nonempty in auto)
 obtain u v where endpt: "(u,v)\<in>?S" and endx: "u=Max(fst ` ?S)"
   using max_member by (auto simp: image_iff)
 obtain r t where start: "(r,t)\<in>?S" and startx: "r=Min(fst ` ?S)"
   using min_member by (auto simp: image_iff)
 have xmax: "fst x\<le>u" if "x\<in>?S" for x
   unfolding endx by (rule Max_ge) (simp, rule imageI[OF that])
 have xmin: "r\<le>fst x" if "x\<in>?S" for x
   unfolding startx by (rule Min_le) (simp, rule imageI[OF that])
 have ep: "(m*u,m*v)\<in>biv_support(leading_form (int rho) (-int s) P)"
   and sp: "(m*r,m*t)\<in>biv_support(leading_form (int rho) (-int s) P)"
   and maxp: "\<forall>x\<in>biv_support(leading_form (int rho) (-int s) P). fst x\<le>m*u"
   and minp: "\<forall>x\<in>biv_support(leading_form (int rho) (-int s) P). m*r\<le>fst x"
   using leadingFace_power_endpoint_pair[where rho=rho and s=s and m=m and u=u and v=v and r=r and t=t,
     OF P R nu s homogeneous endpt start xmax xmin face] by blast+
 have phom: "pair_weight (int rho) (-int s) x=v_degree (int rho) (-int s) P"
   if "x\<in>biv_support(leading_form (int rho) (-int s) P)" for x
   using that unfolding leading_form_def by (simp add: weighted_component_support)
 have ex: "fst e=m*r"
 proof (rule antisym)
   show "fst e\<le>m*r"
     using negative_homogeneous_x_le_of_y_le[OF rho s phom e sp emin[OF sp]] by simp
   show "m*r\<le>fst e" using minp e by blast
 qed
 have fx: "fst f=m*u"
 proof (rule antisym)
   show "fst f\<le>m*u" using maxp f by blast
   show "m*u\<le>fst f"
     using negative_homogeneous_x_le_of_y_le[OF rho s phom ep f fmax[OF ep]] by simp
 qed
 have eeq: "e=(m*r,m*t)" by (rule homogeneous_max_x_unique[OF s phom sp e ex])
 have feq: "f=(m*u,m*v)" by (rule homogeneous_max_x_unique[OF s phom ep f fx])
 show ?thesis using endpt start xmax xmin eeq feq by blast
qed

lemma leadingFace_root_endpoint_scaled_totalDeg_le:
 fixes P::"complex poly_operator" and R::"complex bivariate" and nu::complex
   and rho s m u v::nat and w::int
 assumes P: "P\<in>weyl_algebra" and R: "R\<noteq>0" and nu: "nu\<noteq>0" and s: "0<s"
   and homogeneous: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) x=w"
   and endpt: "(u,v)\<in>biv_support R"
   and xmax: "\<And>x. x\<in>biv_support R \<Longrightarrow> fst x\<le>u"
   and face: "leading_form (int rho) (-int s) P=smult [:nu:] (R^m)"
 shows "m*(u+v)\<le>total_degree P"
proof -
 have occupied: "(m*u,m*v)\<in>biv_support(R^m)"
   by (rule homogeneous_power_max_x_endpoint[OF R s homogeneous endpt xmax])
 have occupied_face: "(m*u,m*v)\<in>biv_support(leading_form (int rho) (-int s) P)"
   using occupied nu by (auto simp: face biv_support_def biv_coeff_def)
 have raw: "(m*u,m*v)\<in>biv_support(pbw_symbol P)"
   using occupied_face by (simp add: leading_form_def weighted_component_support)
 have image_member: "(\<lambda>x. fst x+snd x) (m*u,m*v)\<in>
   (\<lambda>x. fst x+snd x) ` biv_support(pbw_symbol P)"
   by (rule imageI[OF raw])
 have bound: "m*u+m*v\<le>total_degree P"
   unfolding total_degree_def
 proof (rule Max_ge)
   show "finite(insert 0 ((\<lambda>x. fst x+snd x) ` biv_support(pbw_symbol P)))" by simp
   show "m*u+m*v\<in>insert 0 ((\<lambda>x. fst x+snd x) ` biv_support(pbw_symbol P))"
     by (rule insertI2) (use image_member in \<open>simp only: fst_conv snd_conv\<close>)
 qed
 show ?thesis using bound by (simp add: algebra_simps)
qed

lemma negative_face_root_crossing_and_gcd_bound:
 fixes P Q::"complex poly_operator" and R::"complex bivariate" and nu::complex
   and rho s m::nat and w::int
 assumes P: "P\<in>weyl_algebra" and rho: "0<rho" and s: "0<s" and m: "0<m"
   and R: "R\<noteq>0" and nu: "nu\<noteq>0"
   and homogeneous: "\<And>x. x\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) x=w"
   and face: "leading_form (int rho) (-int s) P=smult [:nu:] (R^m)"
   and degree: "total_degree P=m*gcd(total_degree P)(total_degree Q)"
   and e: "e\<in>biv_support(leading_form (int rho) (-int s) P)"
   and f: "f\<in>biv_support(leading_form (int rho) (-int s) P)"
   and emin: "\<And>x. x\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd e\<le>snd x"
   and fmax: "\<And>x. x\<in>biv_support(leading_form (int rho) (-int s) P) \<Longrightarrow> snd x\<le>snd f"
   and positive: "0<pair_grade e" and negative: "pair_grade f<0"
 shows "\<exists>u v r t::nat. (u,v)\<in>biv_support R \<and> (r,t)\<in>biv_support R \<and>
 (\<forall>x\<in>biv_support R. fst x\<le>u) \<and> (\<forall>x\<in>biv_support R. r\<le>fst x) \<and>
 t<r \<and> u<v \<and> r<u \<and> u+v\<le>gcd(total_degree P)(total_degree Q) \<and>
 e=(m*r,m*t) \<and> f=(m*u,m*v)"
proof -
 obtain u v r t where endpt: "(u,v)\<in>biv_support R" and start: "(r,t)\<in>biv_support R"
   and max: "\<forall>x\<in>biv_support R. fst x\<le>u" and min: "\<forall>x\<in>biv_support R. r\<le>fst x"
   and eeq: "e=(m*r,m*t)" and feq: "f=(m*u,m*v)"
   using negative_face_power_inherits_occupied_endpoints[OF P rho s R nu homogeneous face e f emin fmax]
     by blast
 have tr_product: "int(m*t)<int(m*r)" using positive by (simp add: eeq pair_grade_def)
 have tr_nat: "m*t<m*r" using tr_product by (simp only: of_nat_less_iff)
 have tr: "t<r" using tr_nat by (simp only: mult_less_cancel1; blast)
 have uv_product: "int(m*u)<int(m*v)" using negative by (simp add: feq pair_grade_def)
 have uv_nat: "m*u<m*v" using uv_product by (simp only: of_nat_less_iff)
 have uv: "u<v" using uv_nat by (simp only: mult_less_cancel1; blast)
 have ru: "r\<le>u" using max start by auto
 have different: "r\<noteq>u"
 proof
   assume equal: "r=u"
   have endpoint_x: "fst(r,t)=u" by (simp only: fst_conv; rule equal)
   have same: "(r,t)=(u,v)"
     by (rule homogeneous_max_x_unique[OF s homogeneous endpt start endpoint_x])
   show False using same tr uv by auto
 qed
 have strict: "r<u" using ru different by arith
 have xmax: "fst x\<le>u" if "x\<in>biv_support R" for x
   by (rule bspec[OF max that])
 have scaled: "m*(u+v)\<le>total_degree P"
   by (rule leadingFace_root_endpoint_scaled_totalDeg_le[OF P R nu s homogeneous endpt xmax face])
 have scaled_gcd: "m*(u+v)\<le>m*gcd(total_degree P)(total_degree Q)"
 proof -
   have "m*(u+v)\<le>total_degree P" by (rule scaled)
   also have "...=m*gcd(total_degree P)(total_degree Q)" by (rule degree)
   finally show ?thesis .
 qed
 have bound: "u+v\<le>gcd(total_degree P)(total_degree Q)"
   using scaled_gcd m by (simp only: mult_le_cancel1; blast)
 show ?thesis using endpt start max min tr uv strict bound eeq feq by blast
qed

section \<open>Companion Nonmonomial\<close>

lemma poisson_xy_eq_negative_grade_euler:
 fixes R::"complex bivariate"
 shows "biv_poisson R (biv_monom 1 1 1)=biv_monom 1 0 1*biv_dy R-biv_monom 1 1 0*biv_dx R"
 by (simp add: biv_poisson_def biv_dx_monom biv_dy_monom mult.commute)

lemma corner_y_times_dy_coeff:
 "biv_coeff(biv_monom 1 0 1*biv_dy R) i j= of_nat j*biv_coeff R i j" for R::"complex bivariate"
 by (cases j)
    (simp_all add: biv_coeff_def biv_monom_def coeff_monom_mult biv_dy_def coeff_pderiv of_nat_poly
        one_pCons)

lemma corner_x_times_dx_coeff:
 "biv_coeff(biv_monom 1 1 0*biv_dx R) i j= of_nat i*biv_coeff R i j" for R::"complex bivariate"
 by (cases i)
    (simp_all add: biv_coeff_def biv_monom_def coeff_monom_mult biv_dx_def coeff_map_poly
        coeff_pderiv)

lemma poisson_xy_coeff:
 fixes R::"complex bivariate" and e::"nat\<times>nat"
 shows "biv_coeff(biv_poisson R (biv_monom 1 1 1)) (fst e)(snd e)=
   (of_nat(snd e)- of_nat(fst e))*biv_coeff R (fst e)(snd e)"
 by (simp only: poisson_xy_eq_negative_grade_euler biv_coeff_diff corner_y_times_dy_coeff
     corner_x_times_dx_coeff; Groebner_Basis.algebra)

lemma corner_poisson_smult_right:
 "biv_poisson R (smult [:c:] F)=smult [:c:] (biv_poisson R F)" for R F::"complex bivariate"
proof -
 have dx: "biv_dx(smult [:c:] F)=smult [:c:] (biv_dx F)"
   by (rule biv_eqI) (simp add: biv_dx_coeff)
 have dy: "biv_dy(smult [:c:] F)=smult [:c:] (biv_dy F)"
   by (rule biv_eqI) (simp add: biv_dy_coeff)
 have scalar: "smult [:c:] p=[:[:c:]:]*p" for p::"complex bivariate" by simp
 show ?thesis by (simp only: biv_poisson_def dx dy mult_smult_right smult_diff_right)
qed

lemma crossing_poisson_companion_nonmonomial:
 fixes R F::"complex bivariate" and a b::"nat\<times>nat"
 assumes base: "(1,1)\<in>biv_support F" and companion: "biv_poisson R F=R"
 and a: "a\<in>biv_support R" and b: "b\<in>biv_support R"
 and apos: "0<pair_grade a" and bneg: "pair_grade b<0"
 shows "1<card(biv_support F)"
proof (rule ccontr)
 assume no: "\<not>1<card(biv_support F)"
 have unique: "e=(1,1)" if "e\<in>biv_support F" for e
 proof -
   have card: "card(biv_support F)\<le>1" using no by arith
   have same: "\<forall>x\<in>biv_support F. \<forall>y\<in>biv_support F. x=y"
     using card_le_Suc0_iff_eq[where A="biv_support F", OF finite_biv_support] card by simp
   show ?thesis by (rule bspec[OF bspec[OF same that] base])
 qed
 let ?c="biv_coeff F 1 1"
 have c: "?c\<noteq>0" using base by (simp add: biv_support_def)
 have monomial: "F=biv_monom ?c 1 1"
 proof (rule biv_eqI)
   fix i j
   show "biv_coeff F i j=biv_coeff(biv_monom ?c 1 1) i j"
   proof (cases "(i,j)=(1,1)")
     case True then show ?thesis by simp
   next
     case False
     have absent: "(i,j)\<notin>biv_support F" using unique False by blast
     have zero: "biv_coeff F i j=0" using absent by (simp add: biv_support_def)
     have condition: "\<not>(i=1 \<and> j=1)" using False by auto
     show ?thesis by (simp only: biv_coeff_monom condition if_False zero)
   qed
 qed
 have scaled: "F=smult [:?c:] (biv_monom 1 1 1)" using monomial
   by (simp only: endpoint_biv_smult_monom mult_1_right)
 have action: "biv_poisson R F=smult [:?c:] (biv_poisson R (biv_monom 1 1 1))"
   by (rule trans[OF arg_cong[where f="biv_poisson R", OF scaled] corner_poisson_smult_right])
 have coefficient: "?c*(of_nat(snd e)- of_nat(fst e))=1" if e: "e\<in>biv_support R" for e
 proof -
   have nonzero: "biv_coeff R (fst e)(snd e)\<noteq>0" using e by (simp add: biv_support_def)
   have action_coeff: "biv_coeff(biv_poisson R F)(fst e)(snd e)=
     ?c*biv_coeff(biv_poisson R (biv_monom 1 1 1))(fst e)(snd e)"
     using arg_cong[where f="\<lambda>p. biv_coeff p (fst e)(snd e)", OF action]
     by (simp only: biv_coeff_smult)
   have companion_coeff: "biv_coeff(biv_poisson R F)(fst e)(snd e)=biv_coeff R (fst e)(snd e)"
     by (rule arg_cong[where f="\<lambda>p. biv_coeff p (fst e)(snd e)", OF companion])
   have xy: "biv_coeff(biv_poisson R (biv_monom 1 1 1))(fst e)(snd e)=
     (of_nat(snd e)-of_nat(fst e))*biv_coeff R (fst e)(snd e)"
     by (rule poisson_xy_coeff[where R=R and e=e])
   have scalar_equality: "?c*((of_nat(snd e)-of_nat(fst e))*biv_coeff R (fst e)(snd e))=
     biv_coeff R (fst e)(snd e)"
     using action_coeff companion_coeff by (simp only: xy; blast)
   have equality: "(?c*(of_nat(snd e)- of_nat(fst e)))*biv_coeff R (fst e)(snd e)=
     1*biv_coeff R (fst e)(snd e)"
     using scalar_equality by (simp only: mult.assoc mult_1_left)
   show ?thesis using equality nonzero by simp
 qed
 have equal: "(of_nat(snd a)::complex)- of_nat(fst a)= of_nat(snd b)- of_nat(fst b)"
   using coefficient[OF a] coefficient[OF b] c by (metis mult_left_cancel)
 have casts: "(of_int (int(snd a)-int(fst a))::complex)= of_int (int(snd b)-int(fst b))"
   using equal by simp
 have integer: "int(snd a)-int(fst a)=int(snd b)-int(fst b)"
   using casts by (simp only: of_int_eq_iff)
 show False using integer apos bneg by (simp add: pair_grade_def; arith)
qed

section \<open>Companion Endpoint Properness\<close>

lemma companion_endpoint_proper_of_weight:
 fixes rho sigma u v r t f1 f2::int
 assumes rho: "0<rho" and sigma: "sigma<0" and sum: "0<rho+sigma"
 and u: "0<u" and t: "0\<le>t" and start: "t<r"
 and line: "rho*u+sigma*v=rho*r+sigma*t"
 and companion: "rho*f1+sigma*f2=rho+sigma"
 and proportional: "f1*v=f2*u"
 shows "f1<u"
proof -
 let ?q="rho*r+sigma*t"
 have gap: "1\<le>r-t" using start by arith
 have product: "rho\<le>rho*(r-t)"
   using mult_left_mono[OF gap, of rho] rho by simp
 have remainder: "0\<le>(rho+sigma)*t" by (rule mult_nonneg_nonneg) (use sum t in auto)
 have weight: "rho+sigma<?q"
   using product remainder sigma by (simp add: algebra_simps; arith)
 have q: "0<?q" using weight sum by arith
 have cross: "u*(rho+sigma)=f1*(rho*u+sigma*v)"
 proof -
   have expanded: "u*(rho*f1+sigma*f2)=f1*(rho*u+sigma*v)"
     using arg_cong[OF proportional, of "\<lambda>z. sigma*z"] by Groebner_Basis.algebra
   show ?thesis using expanded companion by simp
 qed
 show ?thesis
 proof (rule ccontr)
   assume "\<not>f1<u"
   then have le: "u\<le>f1" by arith
   have smaller: "u*(rho+sigma)<u*?q"
     by (rule mult_strict_left_mono[OF weight u])
   have bigger: "u*?q\<le>f1*?q"
     by (rule mult_right_mono[OF le]) (use q in simp)
   show False using cross line smaller bigger by arith
 qed
qed

lemma companion_endpoint_both_proper_of_weight:
 fixes rho sigma u v r t f1 f2::int
 assumes rho: "0<rho" and sigma: "sigma<0" and sum: "0<rho+sigma"
 and u: "0<u" and v: "0<v" and t: "0\<le>t" and start: "t<r"
 and line: "rho*u+sigma*v=rho*r+sigma*t"
 and companion: "rho*f1+sigma*f2=rho+sigma"
 and proportional: "f1*v=f2*u"
 shows "f1<u \<and> f2<v"
proof -
 have first: "f1<u"
   by (rule companion_endpoint_proper_of_weight[OF rho sigma sum u t start line companion proportional])
 have second: "f2<v"
 proof (rule ccontr)
   assume "\<not>f2<v"
   then have le: "v\<le>f2" by arith
   have smaller: "f1*v<u*v" by (rule mult_strict_right_mono[OF first v])
   have larger: "v*u\<le>f2*u" by (rule mult_right_mono[OF le]) (use u in simp)
   show False using smaller larger proportional by (simp add: mult.commute; arith)
 qed
 show ?thesis using first second by blast
qed

lemma companion_endpoint_both_proper_nat:
 fixes rho k u v r s f1 f2::nat
 assumes k: "0<k" and direction: "k<rho" and u: "0<u" and v: "0<v" and start: "s<r"
 and line: "rho*u+k*s=rho*r+k*v"
 and companion: "rho*f1+k=k*f2+rho"
 and proportional: "f1*v=f2*u"
 shows "f1<u \<and> f2<v"
proof -
 have rho: "0<int rho" using k direction by simp
 have sigma: "-int k<0" using k by simp
 have sum: "0<int rho+(-int k)" using direction by simp
 have uc: "0<int u" using u by simp
 have vc: "0<int v" using v by simp
 have tc: "0\<le>int s" by simp
 have rc: "int s<int r" using start by simp
 have lc: "int rho*int u+(-int k)*int v=int rho*int r+(-int k)*int s"
   using arg_cong[OF line, of int] by (simp only: of_nat_add of_nat_mult; arith)
 have cc: "int rho*int f1+(-int k)*int f2=int rho+(-int k)"
   using arg_cong[OF companion, of int] by (simp only: of_nat_add of_nat_mult; arith)
 have pc: "int f1*int v=int f2*int u"
   using arg_cong[OF proportional, of int] by (simp only: of_nat_mult)
 have result: "int f1<int u \<and> int f2<int v"
   by (rule companion_endpoint_both_proper_of_weight[OF rho sigma sum uc vc tc rc lc cc pc])
 show ?thesis using result by simp
qed

lemma proportional_lattice_point_not_coprime:
 fixes u v f1 f2::nat
 assumes positive: "0<f1" and proper: "f1<u" and proportional: "f1*v=f2*u"
 shows "\<not>coprime u v"
proof
 assume coprime: "coprime u v"
 have divides: "u dvd f1*v" using proportional by (metis dvd_triv_right)
 have f: "u dvd f1" using divides by (simp only: coprime_dvd_mult_left_iff[OF coprime])
 have "u\<le>f1" by (rule dvd_imp_le[OF f positive])
 then show False using proper by arith
qed

lemma proportional_lattice_point_gcd_gt_one:
 fixes u v f1 f2::nat
 assumes positive: "0<f1" and proper: "f1<u" and proportional: "f1*v=f2*u"
 shows "1<gcd u v"
proof -
 have u: "0<u" using positive proper by arith
 have gcd: "0<gcd u v" using u by simp
 have noncoprime: "\<not>coprime u v"
   by (rule proportional_lattice_point_not_coprime[OF positive proper proportional])
 show ?thesis using gcd noncoprime by (simp add: coprime_iff_gcd_eq_1; arith)
qed

section \<open>Primitive Polynomial Corner\<close>

lemma homogeneous_companion_end_nonprimitive:
 fixes R F::"complex bivariate" and rho s u v r t f1 f2::nat and degree::int
 assumes s: "0<s" and direction: "is_direction (int rho) (-int s)"
 and Rhom: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=degree"
 and Fhom: "\<And>d. d\<in>biv_support F \<Longrightarrow> pair_weight (int rho) (-int s) d=int rho-int s"
 and Rend: "(u,v)\<in>biv_support R" and Rstart: "(r,t)\<in>biv_support R"
 and Rmax: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 and Fend: "(f1,f2)\<in>biv_support F"
 and Fmax: "\<And>d. d\<in>biv_support F \<Longrightarrow> fst d\<le>f1"
 and companion: "biv_poisson R F=R"
 and start: "0<pair_grade (r,t)" and endpt: "pair_grade (u,v)<0"
 shows "f1<u \<and> f2<v \<and> 1<gcd u v"
proof -
 have tr: "t<r" using start by (simp add: pair_grade_def)
 have uv: "u<v" using endpt by (simp add: pair_grade_def)
 have ru: "r\<le>u" using Rmax[OF Rstart] by simp
 have up: "0<u" using tr ru by arith
 have vp: "0<v" using up uv by arith
 have sr: "s<rho" using direction by (simp add: is_direction_def)
 have Rnz: "R\<noteq>0" using Rstart by auto
 have base: "(1,1)\<in>biv_support F"
   by (rule homogeneous_companion_base_mem[OF s sr Rnz Fhom companion])
 have nonmonomial: "1<card(biv_support F)"
   by (rule crossing_poisson_companion_nonmonomial[OF base companion Rstart Rend start endpt])
 have f1: "2\<le>f1"
   by (rule homogeneous_companion_end_x_ge_two[OF s direction Fhom base Fmax nonmonomial])
 have endpoint_proportional: "f1*v=f2*u"
   by (rule homogeneous_companion_end_proportional[OF s f1 Rhom Fhom Rend Fend Rmax Fmax companion])
 have line: "rho*u+s*t=rho*r+s*v"
   by (rule homogeneous_endpoints_weight_equation[OF Rhom Rend Rstart])
 have comp: "rho*f1+s=s*f2+rho"
   using homogeneous_endpoints_weight_equation[OF Fhom Fend base] by simp
 have proper: "f1<u \<and> f2<v"
   by (rule companion_endpoint_both_proper_nat[OF s sr up vp tr line comp endpoint_proportional])
 have positive: "0<f1" using f1 by arith
 have gcd: "1<gcd u v"
   by (rule proportional_lattice_point_gcd_gt_one[OF positive conjunct1[OF proper] endpoint_proportional])
 show ?thesis using proper gcd by blast
qed

lemma homogeneous_unit_defect_endpoint_impossible:
 fixes R F::"complex bivariate" and rho s u::nat and q::int
 assumes s: "0<s" and direction: "is_direction (int rho) (-int s)" and q: "0<q"
 and Rhom: "\<And>d. d\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) d=q"
 and Fhom: "\<And>d. d\<in>biv_support F \<Longrightarrow> pair_weight (int rho) (-int s) d=int rho-int s"
 and endpt: "(u,u+1)\<in>biv_support R"
 and max: "\<And>d. d\<in>biv_support R \<Longrightarrow> fst d\<le>u"
 and card: "1<card(biv_support R)" and companion: "biv_poisson R F=R"
 shows False
proof -
 have Rnz: "R\<noteq>0" using endpt by auto
 have nonempty: "biv_support R\<noteq>{}" using Rnz by simp
 have minimum: "Min(fst ` biv_support R)\<in>fst ` biv_support R"
   by (rule Min_in) (use nonempty in auto)
 obtain r t where start: "(r,t)\<in>biv_support R" and minimum: "r=Min(fst ` biv_support R)"
   using minimum by (metis imageE prod.collapse)
 have min: "r\<le>fst d" if "d\<in>biv_support R" for d
   unfolding minimum by (rule Min_le) (use that in auto)
 have ru: "r<u"
 proof -
   have le: "r\<le>u" using max[OF start] by simp
   have unequal: "r\<noteq>u"
   proof
     assume eq: "r=u"
     have unique: "d=(u,u+1)" if d: "d\<in>biv_support R" for d
     proof -
       have x: "fst d=u" using min[OF d] max[OF d] eq by arith
       show ?thesis by (rule homogeneous_max_x_unique[OF s Rhom endpt d x])
     qed
     have subset: "biv_support R\<subseteq>{(u,u+1)}" using unique by blast
     have "card(biv_support R)\<le>1" using card_mono[OF _ subset] by simp
     then show False using card by arith
   qed
   show ?thesis using le unequal by arith
 qed
 have sr: "s<rho" using direction by (simp add: is_direction_def)
 have sz: "0<int s" using s by simp
 have sum: "0<int rho-int s" using sr by simp
 have delta: "0<int u-int r" using ru by simp
 have product: "0<(int rho-int s)*(int u-int r)" by (rule mult_pos_pos[OF sum delta])
 have endweight: "int rho*int u-int s*(int u+1)=q"
   using Rhom[OF endpt] by (simp add: pair_weight_def mult.commute add.commute)
 have startweight: "int rho*int r-int s*int t=q"
   using Rhom[OF start] by (simp add: pair_weight_def mult.commute add.commute)
 have line: "int s*(int r-int t+1)=(int rho-int s)*(int u-int r)"
   using endweight startweight by (simp add: algebra_simps; arith)
 have product_start: "0<int s*(int r-int t+1)" using product line by simp
 have sign: "0<int r-int t+1" using product_start sz by (simp add: zero_less_mult_iff; arith)
 have start_nonnegative: "0\<le>int r-int t" using sign by arith
 have grade_max: "pair_grade d\<le>pair_grade (r,t)" if d: "d\<in>biv_support R" for d
 proof -
   have dw: "int rho*int(fst d)-int s*int(snd d)=q"
     using Rhom[OF d] by (simp add: pair_weight_def mult.commute add.commute)
   have difference: "int s*((int r-int t)-(int(fst d)-int(snd d)))=
     (int rho-int s)*(int(fst d)-int r)"
     using dw startweight by (simp add: algebra_simps; arith)
   have nonnegative: "0\<le>(int rho-int s)*(int(fst d)-int r)"
     by (rule mult_nonneg_nonneg) (use sum min[OF d] in auto)
   have result: "int(fst d)-int(snd d)\<le>int r-int t"
   proof (rule ccontr)
     assume "\<not>int(fst d)-int(snd d)\<le>int r-int t"
     then have negative: "(int r-int t)-(int(fst d)-int(snd d))<0" by arith
     have "int s*((int r-int t)-(int(fst d)-int(snd d)))<0"
       by (rule mult_pos_neg[OF sz negative])
     then show False using difference nonnegative by arith
   qed
   show ?thesis using result by (simp add: pair_grade_def)
 qed
 have start_positive: "0<pair_grade (r,t)"
 proof (rule ccontr)
   assume "\<not>0<pair_grade (r,t)"
   then have diagonal: "r=t" using start_nonnegative by (simp add: pair_grade_def; arith)
   have rpositive: "0<r"
   proof (rule ccontr)
     assume "\<not>0<r"
     then have zero: "r=0" by simp
     show False using startweight q by (simp add: zero diagonal[symmetric])
   qed
   have nonzero_sum: "int rho+(-int s)\<noteq>0" using sum by simp
   have diag: "fst(r,t)=snd(r,t)" using diagonal by simp
   have pos: "0<fst(r,t)" using rpositive by simp
   show False
     by (rule poisson_companion_no_diagonal_homogeneous_max[OF nonzero_sum Rhom Fhom companion start grade_max diag pos])
 qed
 have Fnz: "F\<noteq>0" using companion Rnz by (auto simp: biv_poisson_def)
 have Fnonempty: "biv_support F\<noteq>{}" using Fnz by simp
 have maximum: "Max(fst ` biv_support F)\<in>fst ` biv_support F"
   by (rule Max_in) (use Fnonempty in auto)
 obtain f1 f2 where Fend: "(f1,f2)\<in>biv_support F" and maximum: "f1=Max(fst ` biv_support F)"
   using maximum by (metis imageE prod.collapse)
 have Fmax: "fst d\<le>f1" if "d\<in>biv_support F" for d
   unfolding maximum by (rule Max_ge) (use that in auto)
 have end_negative: "pair_grade(u,u+1)<0" by (simp add: pair_grade_def)
 have bad: "1<gcd u (u+1)"
   using homogeneous_companion_end_nonprimitive[OF s direction Rhom Fhom endpt start max Fend Fmax companion start_positive end_negative]
     by blast
 show False using bad by simp
qed

section \<open>GGV Strict Negative Corner\<close>

lemma counterexample_strict_negative_unit_corner_impossible:
 fixes P Q::"complex poly_operator" and rho s a b n d h::nat
 assumes pair: "is_counterexample_pair P Q" and s: "0<s"
 and direction: "is_direction (int rho) (-int s)"
 and nonmonomial: "in_direction (int rho) (-int s) P"
 and Ppos: "0<v_degree (int rho) (-int s) P"
 and Qpos: "0<v_degree (int rho) (-int s) Q"
 and endpt: "(a,b)\<in>biv_support (leading_form (int rho) (-int s) P)"
 and minimum: "\<And>e. e\<in>biv_support (leading_form (int rho) (-int s) P) \<Longrightarrow> pair_grade(a,b)\<le>pair_grade e"
 and ratio: "v_degree (int rho) (-int s) Q*int d=v_degree (int rho) (-int s) P*int n"
 and n: "1<n" and d: "1<d" and cop: "coprime n d" and h: "2\<le>h"
 and a: "a=d*(h-1)" and b: "b=d*h"
 shows False
proof -
 let ?rho="int rho" let ?sigma="-int s"
 let ?A="leading_form ?rho ?sigma P"
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have np: "0<n" and dp: "0<d" using n d by arith+
 have ratioNat: "nat(v_degree ?rho ?sigma Q)*d=nat(v_degree ?rho ?sigma P)*n"
 proof -
   have cast: "int(nat(v_degree ?rho ?sigma Q)*d)=int(nat(v_degree ?rho ?sigma P)*n)"
     using ratio Ppos Qpos by simp
   show ?thesis using cast by (simp only: of_nat_eq_iff)
 qed
 have copdn: "coprime d n" using cop by (simp add: coprime_commute)
 obtain R nu mu q where R: "R\<noteq>0" and nu: "nu\<noteq>0" and mu: "mu\<noteq>0"
 and Rhom: "weighted_homogeneous ?rho ?sigma q R"
 and weight: "v_degree ?rho ?sigma P=int d*q"
 and Pface: "?A=[:[:nu:]:]*R^d"
 and Qface: "leading_form ?rho ?sigma Q=[:[:mu:]:]*R^n"
   using counterexample_leading_faces_homogeneous_common_root[OF pair direction np dp copdn ratioNat]
     by blast
 have q: "0<q"
 proof (rule ccontr)
   assume "\<not>0<q"
   then have nonpositive: "q\<le>0" by arith
   have "int d*q\<le>0" by (rule mult_nonneg_nonpos) (use nonpositive in auto)
   then show False using weight Ppos by arith
 qed
 obtain F0 where F0hom: "weighted_homogeneous ?rho ?sigma (?rho+?sigma) F0"
 and bracket: "biv_poisson ?A F0=?A"
   using ggv_preliminary_companion_proved pair direction by blast
 let ?F="[:[:of_nat d:]:]*F0"
 have Fhom: "weighted_homogeneous ?rho ?sigma (?rho+?sigma) ?F"
 unfolding weighted_homogeneous_def
 proof (intro ballI)
   fix e assume member: "e\<in>biv_support ?F"
   have raw: "e\<in>biv_support F0" using member by (auto simp: biv_support_def biv_coeff_def)
   show "pair_weight ?rho ?sigma e=?rho+?sigma"
     using F0hom raw unfolding weighted_homogeneous_def by blast
 qed
 have power_bracket: "biv_poisson ([:[:nu:]:]*R^d) F0=[:[:nu:]:]*R^d"
   using bracket by (simp only: Pface)
 have companion: "biv_poisson R ?F=R"
   by (rule poisson_power_companion_cancel[OF nu dp R power_bracket])
 have nonempty: "biv_support R\<noteq>{}" using R by simp
 have maximum: "Max(fst ` biv_support R)\<in>fst ` biv_support R"
   by (rule Max_in) (use nonempty in auto)
 have minimumX: "Min(fst ` biv_support R)\<in>fst ` biv_support R"
   by (rule Min_in) (use nonempty in auto)
 obtain u v where Rend: "(u,v)\<in>biv_support R" and maxeq: "u=Max(fst ` biv_support R)"
   using maximum by (metis imageE prod.collapse)
 obtain r t where Rstart: "(r,t)\<in>biv_support R" and mineq: "r=Min(fst ` biv_support R)"
   using minimumX by (metis imageE prod.collapse)
 have max: "fst e\<le>u" if "e\<in>biv_support R" for e
   unfolding maxeq by (rule Max_ge) (use that in auto)
 have min: "r\<le>fst e" if "e\<in>biv_support R" for e
   unfolding mineq by (rule Min_le) (use that in auto)
 have hom: "pair_weight ?rho ?sigma e=q" if "e\<in>biv_support R" for e
   using Rhom that unfolding weighted_homogeneous_def by blast
 have scalarface: "?A=smult [:nu:] (R^d)" using Pface by simp
 have powered: "(d*u,d*v)\<in>biv_support ?A \<and> (d*r,d*t)\<in>biv_support ?A \<and>
   (\<forall>e\<in>biv_support ?A. fst e\<le>d*u) \<and> (\<forall>e\<in>biv_support ?A. d*r\<le>fst e)"
 proof (rule leadingFace_power_endpoint_pair[where P=P and R=R and mu=nu and rho=rho
   and s=s and m=d and u=u and v=v and r=r and t=t and degree=q])
   show "P\<in>weyl_algebra" by (rule P)
   show "R\<noteq>0" by (rule R)
   show "nu\<noteq>0" by (rule nu)
   show "0<s" by (rule s)
   show "\<And>e. e\<in>biv_support R \<Longrightarrow> pair_weight (int rho) (-int s) e=q"
     by (rule hom)
   show "(u,v)\<in>biv_support R" by (rule Rend)
   show "(r,t)\<in>biv_support R" by (rule Rstart)
   show "\<And>e. e\<in>biv_support R \<Longrightarrow> fst e\<le>u" by (rule max)
   show "\<And>e. e\<in>biv_support R \<Longrightarrow> r\<le>fst e" by (rule min)
   show "leading_form (int rho) (-int s) P=smult [:nu:] (R^d)" by (rule scalarface)
 qed
 have Ahom: "weighted_homogeneous ?rho ?sigma (v_degree ?rho ?sigma P) ?A"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have sr: "s<rho" using direction by (simp add: is_direction_def)
 have apos: "0<int rho-int s" using sr by simp
 have sz: "0<int s" using s by simp
 have Aweight: "int rho*int(fst e)-int s*int(snd e)=v_degree ?rho ?sigma P"
   if "e\<in>biv_support ?A" for e
   using Ahom that by (simp add: weighted_homogeneous_def pair_weight_def mult.commute)
 have maxA: "fst e\<le>a" if e: "e\<in>biv_support ?A" for e
 proof (rule ccontr)
   assume "\<not>fst e\<le>a"
   then have delta: "0<int(fst e)-int a" by simp
   have product: "0<(int rho-int s)*(int(fst e)-int a)"
     by (rule mult_pos_pos[OF apos delta])
   have grade: "0\<le>(int(fst e)-int(snd e))-(int a-int b)"
     using minimum[OF e] by (simp add: pair_grade_def)
   have nonnegative: "0\<le>int s*((int(fst e)-int(snd e))-(int a-int b))"
     by (rule mult_nonneg_nonneg) (use sz grade in auto)
   have equality: "int s*((int(fst e)-int(snd e))-(int a-int b))=
     -(int rho-int s)*(int(fst e)-int a)"
     using Aweight[OF e] Aweight[OF endpt] by (simp add: algebra_simps; linarith)
   show False using product nonnegative equality by arith
 qed
 have da: "d*u\<le>a" using maxA[OF conjunct1[OF powered]] by simp
 have Aupper: "\<forall>e\<in>biv_support ?A. fst e\<le>d*u" using powered by blast
 have ad: "a\<le>d*u" using bspec[OF Aupper endpt] by (simp only: fst_conv)
 have aeq: "a=d*u" using da ad by arith
 have yprod: "int s*int b=int s*int(d*v)"
   using Aweight[OF endpt] Aweight[OF conjunct1[OF powered]]
   by (simp only: fst_conv snd_conv aeq; linarith)
 have snz: "int s\<noteq>0" using s by simp
 have integer_y: "int b=int(d*v)"
   using yprod by (simp only: mult_left_cancel[OF snz])
 have beq: "b=d*v" using integer_y by (simp only: of_nat_eq_iff)
 have du: "d*u=d*(h-1)" by (rule trans[OF aeq[symmetric] a])
 have dv: "d*v=d*h" by (rule trans[OF beq[symmetric] b])
 have u: "u=h-1" using du dp by simp
 have v: "v=h" using dv dp by simp
 have vu: "v=u+1" using u v h by arith
 have rootcard: "1<card(biv_support R)"
 proof (rule ccontr)
   assume no: "\<not>1<card(biv_support R)"
   have card: "card(biv_support R)\<le>1" using no by arith
   have same: "\<forall>x\<in>biv_support R. \<forall>y\<in>biv_support R. x=y"
     using card_le_Suc0_iff_eq[where A="biv_support R", OF finite_biv_support] card by simp
   have unique: "e=(u,v)" if "e\<in>biv_support R" for e
     by (rule bspec[OF bspec[OF same that] Rend])
   have mono: "R=biv_monom (biv_coeff R u v) u v"
   proof (rule biv_eqI)
     fix i j
     show "biv_coeff R i j=biv_coeff (biv_monom (biv_coeff R u v) u v) i j"
     proof (cases "(i,j)=(u,v)")
       case True then show ?thesis by simp
     next
       case False
       have absent: "(i,j)\<notin>biv_support R" using unique False by blast
       have zero: "biv_coeff R i j=0" using absent by (simp add: biv_support_def)
       have condition: "\<not>(i=u \<and> j=v)" using False by auto
       show ?thesis by (simp only: biv_coeff_monom condition if_False zero)
     qed
   qed
   have transported: "smult [:nu:] (R^d)=
     biv_monom (nu*(biv_coeff R u v)^d) (d*u) (d*v)"
     using arg_cong[OF mono, of "\<lambda>T. smult [:nu:] (T^d)"]
     by (simp only: corner_biv_monom_power endpoint_biv_smult_monom)
   have Ashape: "?A=biv_monom (nu*(biv_coeff R u v)^d) (d*u) (d*v)"
     using scalarface transported by (rule trans)
   have subset: "biv_support ?A\<subseteq>{(d*u,d*v)}"
     by (auto simp: Ashape biv_support_def prod_eq_iff)
   have bound: "card(biv_support ?A)\<le>1"
     using card_mono[OF _ subset] by simp
   show False using bound nonmonomial by (simp add: in_direction_def)
 qed
 have rootend: "(u,u+1)\<in>biv_support R" using Rend by (simp only: vu)
 have Fhom': "pair_weight ?rho ?sigma e=int rho-int s" if "e\<in>biv_support ?F" for e
   using Fhom that by (simp add: weighted_homogeneous_def)
 show False
   by (rule homogeneous_unit_defect_endpoint_impossible[OF s direction q hom Fhom' rootend max rootcard companion])
qed

lemma ggv_strict_negative_corner_proved:
 "\<forall>P Q::complex poly_operator. \<forall>rho sigma::int. \<forall>a b n d h::nat.
 is_counterexample_pair P Q \<longrightarrow> is_direction rho sigma \<longrightarrow> sigma<0 \<longrightarrow>
 in_direction rho sigma P \<longrightarrow> in_direction rho sigma Q \<longrightarrow>
 0<v_degree rho sigma P \<longrightarrow> 0<v_degree rho sigma Q \<longrightarrow>
 \<not>v_degree rho sigma P dvd v_degree rho sigma Q \<longrightarrow>
 \<not>v_degree rho sigma Q dvd v_degree rho sigma P \<longrightarrow>
 (a,b)\<in>biv_support (leading_form rho sigma P) \<longrightarrow>
 (\<forall>e\<in>biv_support (leading_form rho sigma P). pair_grade(a,b)\<le>pair_grade e) \<longrightarrow>
 v_degree rho sigma Q*int d=v_degree rho sigma P*int n \<longrightarrow>
 1<n \<longrightarrow> 1<d \<longrightarrow> coprime n d \<longrightarrow> 2\<le>h \<longrightarrow>
 \<not>((of_nat a::rat)/ of_nat d= of_nat h-1 \<and> (of_nat b::rat)/ of_nat d= of_nat h)"
proof (intro allI impI notI)
 fix P Q::"complex poly_operator" and rho sigma::int and a b n d h::nat
 assume pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and sigma: "sigma<0" and nonmonomial: "in_direction rho sigma P"
 and Qnonmonomial: "in_direction rho sigma Q"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and nd1: "\<not>v_degree rho sigma P dvd v_degree rho sigma Q"
 and nd2: "\<not>v_degree rho sigma Q dvd v_degree rho sigma P"
 and endpt: "(a,b)\<in>biv_support (leading_form rho sigma P)"
 and minimum: "\<forall>e\<in>biv_support (leading_form rho sigma P). pair_grade(a,b)\<le>pair_grade e"
 and ratio: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n"
 and n: "1<n" and d: "1<d" and cop: "coprime n d" and h: "2\<le>h"
 and corner: "(of_nat a::rat)/ of_nat d= of_nat h-1 \<and> (of_nat b::rat)/ of_nat d= of_nat h"
 let ?r="nat rho" let ?s="nat(-sigma)"
 have rho: "0<rho" using direction sigma by (simp add: is_direction_def; arith)
 have rcast: "int ?r=rho" using rho by simp
 have scast: "-int ?s=sigma" using sigma by simp
 have spos: "0<?s" using sigma by simp
 have dc: "(of_nat d::rat)\<noteq>0" using d by simp
 have aQ: "(of_nat a::rat)=(of_nat h-1) * of_nat d"
   using conjunct1[OF corner] dc by (simp add: nonzero_divide_eq_eq)
 have bQ: "(of_nat b::rat)= of_nat h * of_nat d"
   using conjunct2[OF corner] dc by (simp add: nonzero_divide_eq_eq)
 have subtraction: "(of_nat(h-1)::rat)= of_nat h-1" using h by simp
 have a: "a=d*(h-1)" using aQ
   by (simp only: subtraction[symmetric] of_nat_mult[symmetric] of_nat_eq_iff;
       simp add: mult.commute)
 have b: "b=d*h" using bQ
   by (simp only: of_nat_mult[symmetric] of_nat_eq_iff; simp add: mult.commute)
 have dir: "is_direction (int ?r) (-int ?s)" using direction by (simp only: rcast scast)
 have mono: "in_direction (int ?r) (-int ?s) P" using nonmonomial by (simp only: rcast scast)
 have PP: "0<v_degree (int ?r) (-int ?s) P" using Ppos by (simp only: rcast scast)
 have QQ: "0<v_degree (int ?r) (-int ?s) Q" using Qpos by (simp only: rcast scast)
 have endpoint: "(a,b)\<in>biv_support (leading_form (int ?r) (-int ?s) P)"
   using endpt by (simp only: rcast scast)
 have min: "pair_grade(a,b)\<le>pair_grade e"
   if "e\<in>biv_support (leading_form (int ?r) (-int ?s) P)" for e
   using minimum that by (simp only: rcast scast; blast)
 have ratio': "v_degree (int ?r) (-int ?s) Q*int d=v_degree (int ?r) (-int ?s) P*int n"
   using ratio by (simp only: rcast scast)
 show False by (rule counterexample_strict_negative_unit_corner_impossible[
   OF pair spos dir mono PP QQ endpoint min ratio' n d cop h a b])
qed

end
