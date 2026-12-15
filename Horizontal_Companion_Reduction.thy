theory Horizontal_Companion_Reduction
  imports Weyl_Symbol_Contractions Scalar_Companion_Classification
    Sparse_Polynomial_Rigidity GGV_Companion_Theory Crossing_Base_Exclusions
    Ordered_Crossing_Ratios Diagonal_Binomial_Dispatch Companion_Endpoint_Geometry
begin

text \<open>Horizontal companions, scalar reductions, horizontal squares, small-crossing data
carrier, and companion support.\<close>

section \<open>Horizontal Companion\<close>

definition HorizComp::"nat \<Rightarrow> complex poly \<Rightarrow> complex poly \<Rightarrow> bool" where
 "HorizComp a g f \<longleftrightarrow> f*pderiv g-[:of_nat a:]*pderiv f*g=g"

lemma HorizComp_natDegree_f_pos:
 assumes h: "HorizComp a g f" and g: "0<degree g"
 shows "0<degree f"
proof (rule ccontr)
 assume "\<not>0<degree f"
 then have fzero: "degree f=0" by simp
 obtain c where fc: "f=[:c:]" using degree_eq_zeroE[OF fzero] by blast
 have eq: "[:c:]*pderiv g=g" using h by (simp add: HorizComp_def fc pderiv_pCons)
 have scalar: "smult c (pderiv g)=g" using eq by simp
 have bound: "degree g\<le>degree(pderiv g)"
 proof -
   have "degree g=degree(smult c (pderiv g))" by (rule arg_cong[OF scalar[symmetric]])
   also have "...\<le>degree(pderiv g)" by (rule degree_smult_le)
   finally show ?thesis .
 qed
 show False using bound g by (simp add: degree_pderiv)
qed

lemma HorizComp_root_slope:
 fixes g f::"complex poly"
 assumes h: "HorizComp a g f" and g: "g\<noteq>0" and root: "poly g beta=0"
 shows "poly f beta=0 \<and> (of_nat(rootMultiplicity beta g)-of_nat a)*poly(pderiv f)beta=1"
proof -
 have jpos: "0 < order beta g" using root order_gt_0_iff[OF g] by simp
 obtain k where jk: "order beta g=Suc k" using jpos by (cases "order beta g") auto
 obtain u where gu: "g=[:-beta,1:]^Suc k*u" and und: "\<not>[:-beta,1:] dvd u"
   using order_decomp[OF g, of beta] unfolding jk by blast
 have unz: "poly u beta\<noteq>0" using und by (simp add: poly_eq_0_iff_dvd)
 let ?B="[:-beta,1:]"
 let ?D="[:of_nat(Suc k):]*u+?B*pderiv u"
 have bnz: "?B\<noteq>0" by simp
 have bknz: "?B^k\<noteq>0" using bnz by simp
 have dg: "pderiv g=?B^k*?D"
   unfolding gu pderiv_mult pderiv_power_Suc
   by (simp add: pderiv_pCons algebra_simps smult_add_right smult_diff_right)
 have e1: "?B^k*(f*?D-[:of_nat a:]*pderiv f*?B*u)=?B^k*(?B*u)"
 proof -
   have "?B^k*(f*?D-[:of_nat a:]*pderiv f*?B*u)=f*pderiv g-[:of_nat a:]*pderiv f*g"
     by (simp only: dg; simp only: gu power_Suc; Groebner_Basis.algebra)
   also have "...=g" by (rule h[unfolded HorizComp_def])
   also have "...=?B^k*(?B*u)" by (simp only: gu power_Suc; Groebner_Basis.algebra)
   finally show ?thesis .
 qed
 have one: "f*?D-[:of_nat a:]*pderiv f*?B*u=?B*u"
   using e1 by (simp only: mult_left_cancel[OF bknz])
 have eval: "poly f beta*(of_nat(Suc k)*poly u beta)=0"
   using arg_cong[where f="\<lambda>p. poly p beta", OF one] by simp
 have successor_nonzero: "(of_nat(Suc k)::complex)\<noteq>0"
   by (simp only: of_nat_eq_0_iff Suc_not_Zero not_False_eq_True)
 have fa: "poly f beta=0" using eval successor_nonzero unz
   by (auto simp only: mult_eq_0_iff)
 obtain v where fv: "f=?B*v" using fa unfolding poly_eq_0_iff_dvd dvd_def by blast
 have df: "pderiv f=v+?B*pderiv v" unfolding fv pderiv_mult by (simp add: pderiv_pCons)
 have e2: "?B*(v*?D-[:of_nat a:]*(v+?B*pderiv v)*u)=?B*u"
 proof -
   have "?B*(v*?D-[:of_nat a:]*(v+?B*pderiv v)*u)=f*?D-[:of_nat a:]*pderiv f*?B*u"
     by (simp only: df; simp only: fv; Groebner_Basis.algebra)
   also have "...=?B*u" by (rule one)
   finally show ?thesis .
 qed
 have two: "v*?D-[:of_nat a:]*(v+?B*pderiv v)*u=u"
   using e2 by (simp only: mult_left_cancel[OF bnz])
 have evaluated:
   "poly v beta*(of_nat(Suc k)*poly u beta)-of_nat a*poly v beta*poly u beta=poly u beta"
   using arg_cong[where f="\<lambda>p. poly p beta", OF two] by (simp add: mult.assoc)
 have calculation: "(b*(j*u)-a*b*u)-u=((j-a)*b-1)*u" for a b j u::complex by Groebner_Basis.algebra
 have product: "((of_nat(Suc k)-of_nat a)*poly v beta-1)*poly u beta=0"
   using evaluated by (simp only: calculation[symmetric] diff_self)
 have slope: "(of_nat(Suc k)-of_nat a)*poly v beta=1" using product unz by auto
 show ?thesis using slope fa g by (simp add: df rootMultiplicity_eq_order jk)
qed

lemma HorizComp_degree_identity_of_f_degree_ge_two:
 fixes g f::"complex poly"
 assumes h: "HorizComp a g f" and g: "0<degree g" and f: "2\<le>degree f"
 shows "degree g=a*degree f"
proof -
 let ?e="degree g" let ?L="degree f"
 have gnz: "g\<noteq>0" using g by auto
 have fnz: "f\<noteq>0" using f by auto
 have lead: "coeff f ?L*coeff g ?e\<noteq>0" using fnz gnz by simp
 have index: "?L+(?e-1)=(?L-1)+?e" using g f by arith
 have left: "coeff(f*pderiv g)((?L-1)+?e)=coeff f ?L*coeff(pderiv g)(?e-1)"
   by (simp only: index[symmetric]; rule coeff_mult_of_degree_le) (simp_all add: degree_pderiv)
 have right: "coeff(pderiv f*g)((?L-1)+?e)=coeff(pderiv f)(?L-1)*coeff g ?e"
   by (rule coeff_mult_of_degree_le) (simp_all add: degree_pderiv)
 have above: "coeff g ((?L-1)+?e)=0" by (rule coeff_eq_0) (use f in arith)
 have df: "coeff(pderiv f)(?L-1) = of_nat ?L*coeff f ?L" using f by (simp add: coeff_pderiv)
 have dg: "coeff(pderiv g)(?e-1) = of_nat ?e*coeff g ?e" using g by (simp add: coeff_pderiv)
 have scalar_product: "[:of_nat a:]*pderiv f*g=smult (of_nat a) (pderiv f*g)" by simp
 have raw: "coeff(f*pderiv g-[:of_nat a:]*pderiv f*g)((?L-1)+?e)=coeff g ((?L-1)+?e)"
   by (rule arg_cong[where f="\<lambda>p. coeff p ((?L-1)+?e)", OF h[unfolded HorizComp_def]])
 have expanded:
   "coeff(f*pderiv g)((?L-1)+?e)-of_nat a*coeff(pderiv f*g)((?L-1)+?e)=coeff g ((?L-1)+?e)"
   using raw by (simp only: scalar_product coeff_diff coeff_smult)
 have eq: "coeff f ?L*(of_nat ?e*coeff g ?e)-of_nat a*((of_nat ?L*coeff f ?L)*coeff g ?e)=0"
   using expanded by (simp only: left right above df dg)
 have calculation: "b*(e*c)-a*((L*b)*c)=(e-a*L)*(b*c)" for a b c e L::complex
   by Groebner_Basis.algebra
 have cast: "(of_nat ?e::complex) = of_nat a * of_nat ?L"
   using eq lead by (simp only: calculation; auto)
 show ?thesis using cast by (simp only: of_nat_mult[symmetric] of_nat_eq_iff)
qed

lemma HorizComp_exists_rootMultiplicity_gt_a:
 assumes h: "HorizComp a g f" and g: "0<degree g" and a: "a<degree g"
 shows "\<exists>beta. poly g beta=0 \<and> a<rootMultiplicity beta g"
proof -
 have f: "0<degree f" by (rule HorizComp_natDegree_f_pos[OF h g])
 have gnz: "g\<noteq>0" using g by auto
 have fnz: "f\<noteq>0" using f by auto
 obtain beta where root: "poly g beta=0" and max: "\<forall>z. poly g z=0 \<longrightarrow> rootMultiplicity z g\<le>rootMultiplicity beta g"
   using exists_max_rootMultiplicity[OF g] by blast
 have roots: "poly f z=0" if "poly g z=0" for z using HorizComp_root_slope[OF h gnz that] by blast
 have maximum: "rootMultiplicity z g\<le>rootMultiplicity beta g" if root_z: "poly g z=0" for z
   by (rule mp[OF spec[OF max, of z] root_z])
 have bound: "degree g\<le>rootMultiplicity beta g*degree f"
   by (rule degree_le_maxMultiplicity_mul_companionDegree[OF gnz fnz roots maximum])
 have different: "rootMultiplicity beta g\<noteq>a" using HorizComp_root_slope[OF h gnz root] by auto
 have lower: "a\<le>rootMultiplicity beta g"
 proof (cases "degree f=1")
   case True show ?thesis using bound a True by simp
 next
   case False
   have large: "2\<le>degree f" using False f by arith
   have equality: "degree g=a*degree f"
     by (rule HorizComp_degree_identity_of_f_degree_ge_two[OF h g large])
   show ?thesis using bound f by (simp only: equality mult_le_cancel_right; auto)
 qed
 show ?thesis using root lower different by auto
qed

lemma HorizComp_exists_nonzero_rootMultiplicity_gt_a:
 assumes h: "HorizComp a g f" and g: "0<degree g"
   and a: "a<degree g" and zero: "rootMultiplicity 0 g<a"
 shows "\<exists>beta. beta\<noteq>0 \<and> poly g beta=0 \<and> a<rootMultiplicity beta g"
proof -
 obtain beta where root: "poly g beta=0" and greater: "a<rootMultiplicity beta g"
   using HorizComp_exists_rootMultiplicity_gt_a[OF h g a] by blast
 have nonzero: "beta\<noteq>0"
 proof
   assume beta_zero: "beta=0"
   have "a<rootMultiplicity 0 g" using greater by (simp only: beta_zero)
   then show False using zero by arith
 qed
 show ?thesis by (rule exI[of _ beta]) (rule conjI[OF nonzero conjI[OF root greater]])
qed

lemma power_rootMultiplicity_lt_termCount:
 fixes g::"complex poly"
 assumes g: "g\<noteq>0" and beta: "beta\<noteq>0"
 shows "k*rootMultiplicity beta g<termCount(g^k)"
proof -
 have power: "g^k\<noteq>0" using g by simp
 show ?thesis using rootMultiplicity_lt_termCount[OF power beta]
   by (simp only: rootMultiplicity_eq_order[OF power, symmetric] native_rootMultiplicity_power)
qed

lemma HorizComp_mass_six_parameters:
 assumes h: "HorizComp a g f" and g: "0<degree g"
   and a: "a<degree g" and zero: "rootMultiplicity 0 g<a"
 and k: "2\<le>k" and terms: "termCount(g^k)\<le>6"
 shows "k=2 \<and> a=1 \<and> (\<exists>beta. beta\<noteq>0 \<and> poly g beta=0 \<and> rootMultiplicity beta g=2)"
proof -
 obtain beta where beta: "beta\<noteq>0" and root: "poly g beta=0" and greater: "a<rootMultiplicity beta g"
   using HorizComp_exists_nonzero_rootMultiplicity_gt_a[OF h g a zero] by blast
 have gnz: "g\<noteq>0" using g by auto
 have product: "k*rootMultiplicity beta g<6"
   using power_rootMultiplicity_lt_termCount[OF gnz beta, of k] terms by arith
 have apositive: "0<a" using zero by arith
 have two: "2\<le>rootMultiplicity beta g" using greater apositive by arith
 have boundq: "2*rootMultiplicity beta g\<le>k*rootMultiplicity beta g" by (rule mult_le_mono1[OF k])
 have boundk: "k*2\<le>k*rootMultiplicity beta g" by (rule mult_le_mono2[OF two])
 have q: "rootMultiplicity beta g=2" using product boundq two by arith
 have exponent: "k=2" using product boundk k by arith
 have base: "a=1" using greater q apositive by arith
 show ?thesis using exponent base beta root q by blast
qed

lemma HorizComp_all_roots_double:
 assumes h: "HorizComp 1 g f" and g: "0<degree g" and zero: "rootMultiplicity 0 g<1"
 and terms: "termCount(g^2)\<le>6"
 shows "\<forall>beta. poly g beta=0 \<longrightarrow> rootMultiplicity beta g=2"
proof -
 have gnz: "g\<noteq>0" using g by auto
 have count_zero: "rootMultiplicity 0 g=0" using zero by arith
 have order_zero: "order (0::complex) g=0"
   using count_zero by (simp only: rootMultiplicity_eq_order[OF gnz])
 have zero_equivalence: "0 < order (0::complex) g \<longleftrightarrow> poly g 0=0"
   by (rule order_gt_0_iff[OF gnz])
 have gzero: "poly g 0\<noteq>0" using zero_equivalence by (simp add: order_zero)
 show ?thesis
 proof (intro allI impI)
   fix beta assume root: "poly g beta=0"
   have order_positive: "0 < order beta g" by (rule iffD2[OF order_gt_0_iff[OF gnz] root])
   have positive: "0<rootMultiplicity beta g"
     using order_positive by (simp only: rootMultiplicity_eq_order[OF gnz])
   have upper: "rootMultiplicity beta g\<le>2" by (rule rootMultiplicity_le_two[OF gzero terms])
   have different: "rootMultiplicity beta g\<noteq>1" using HorizComp_root_slope[OF h gnz root] by auto
   show "rootMultiplicity beta g=2" using positive upper different by arith
 qed
qed

section \<open>Horizontal Scalar Reduction\<close>

lemma horizontal_Y_substitution:
 "biv_univariate_eval(g::complex poly)(biv_monom 1 0 1) = map_poly (\<lambda>c. [:c:])g"
proof -
 have Y: "(biv_monom 1 0 1::complex bivariate) = [:0,1:]"
   by (simp add: biv_monom_def monom_altdef one_pCons)
 have constant_monom: "(biv_monom c 0 0::complex bivariate) = [:[:c:]:]" for c
   by (simp only: biv_monom_def monom_0)
 show ?thesis
 proof (induction g)
   case 0 show ?case by simp
 next
   case (pCons a g)
   have mapped: "map_poly (\<lambda>c::complex. [:c:]) (pCons a g) = 
     pCons [:a:] (map_poly (\<lambda>c. [:c:]) g)"
     by (simp add: map_poly_pCons)
   have induction_Y: "biv_univariate_eval g [:0,1:] = map_poly (\<lambda>c. [:c:]) g"
     using pCons.IH by (simp only: Y)
   have evaluated: "biv_univariate_eval (pCons a g) (biv_monom 1 0 1) = 
     [:[:a:]:] + [:0,1:] * map_poly (\<lambda>c. [:c:]) g"
     by (simp only: biv_univariate_eval_pCons constant_monom Y induction_Y)
   show ?case
     by (simp only: evaluated mapped;
       simp add: mult_pCons_left crossing_inner_unit smult_1_left add_pCons)
 qed
qed

lemma horizontal_base_coeff_general:
 "biv_coeff(biv_monom 1 a 0 * biv_univariate_eval(g::complex poly)(biv_monom 1 0 1)) i j = 
 (if i = a then coeff g j else 0)"
 by (simp only: horizontal_Y_substitution; simp add: biv_monom_def coeff_monom_mult coeff_map_poly
     biv_coeff_def coeff_pCons split: if_splits)

lemma horizontal_homogeneous_shape:
 fixes F::"complex bivariate" and a::nat
 assumes homogeneous: "weighted_homogeneous 1 0 (int a) F"
 shows "\<exists>g::complex poly. F = biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)"
proof -
 let ?g="map_poly (\<lambda>q. coeff q a) F"
 have shape: "F = biv_monom 1 a 0 * biv_univariate_eval ?g(biv_monom 1 0 1)"
 proof (rule biv_eqI)
  fix i j
  have zero: "i\<noteq>a \<Longrightarrow> biv_coeff F i j = 0"
  proof -
   assume other: "i\<noteq>a"
   have "(i,j)\<notin>biv_support F"
    using homogeneous other by (auto simp: weighted_homogeneous_def pair_weight_def)
   then show "biv_coeff F i j = 0" by (simp add: biv_support_def)
  qed
  show "biv_coeff F i j = biv_coeff(biv_monom 1 a 0 * biv_univariate_eval ?g(biv_monom 1 0 1)) i j"
   using zero
     by (simp only: horizontal_base_coeff_general; cases "i = a"; simp add: coeff_map_poly
         biv_coeff_def)
 qed
 show ?thesis using shape by blast
qed

lemma horizontal_nonzero_homogeneous_shape:
 fixes R::"complex bivariate" and m::int
 assumes nonzero: "R\<noteq>0" and homogeneous: "weighted_homogeneous 1 0 m R"
 shows "\<exists>a::nat. \<exists>g::complex poly. m = int a \<and> g\<noteq>0 \<and>
 R = biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)"
proof -
 have nonempty: "biv_support R\<noteq>{}" using nonzero
   by (simp only: biv_support_empty_iff not_False_eq_True)
 obtain e where e: "e\<in>biv_support R" using nonempty by blast
 have m: "m = int(fst e)" using homogeneous e
   by (simp add: weighted_homogeneous_def pair_weight_def)
 have hom: "weighted_homogeneous 1 0 (int(fst e))R" by (simp only: m[symmetric]; rule homogeneous)
 obtain g where shape: "R = biv_monom 1 (fst e)0 * biv_univariate_eval g(biv_monom 1 0 1)"
  using horizontal_homogeneous_shape[OF hom] by blast
 have g: "g\<noteq>0" using nonzero shape by auto
 show ?thesis using m shape g by blast
qed

lemma horizontal_poisson_formula:
 fixes g f::"complex poly" and a::nat
 shows "biv_poisson(biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1))
 (biv_monom 1 1 0 * biv_univariate_eval f(biv_monom 1 0 1)) = 
 biv_monom 1 a 0 * biv_univariate_eval(f * pderiv g - [:of_nat a:] * g * pderiv f)(biv_monom 1 0 1)"
proof -
 let ?X="biv_monom 1 1 0::complex bivariate" let ?Y="biv_monom 1 0 1::complex bivariate"
 let ?A="biv_monom 1 a 0::complex bivariate"
 let ?U="biv_univariate_eval g ?Y" let ?V="biv_univariate_eval f ?Y"
 let ?U'="biv_univariate_eval(pderiv g)?Y" let ?V'="biv_univariate_eval(pderiv f)?Y"
 have rx: "?X * biv_dx(?A * ?U) = ?A * (biv_monom(of_nat a)0 0 * ?U)"
  using euler_crossing_x[of a 0 g 0 1] by simp
 have ry: "?Y * biv_dy(?A * ?U) = ?A * (?Y * ?U')"
  using euler_crossing_y[of a 0 g 0 1]
  by (simp add: biv_monom_def monom_0 one_pCons smult_1_left; simp only: crossing_inner_unit
      smult_1_left)
 have fx: "?X * biv_dx(?X * ?V) = ?X * ?V"
  using euler_crossing_x[of 1 0 f 0 1]
  by (simp add: biv_monom_def monom_0 one_pCons smult_1_left; simp only: crossing_inner_unit
      smult_1_left)
 have fy: "?Y * biv_dy(?X * ?V) = ?X * (?Y * ?V')"
  using euler_crossing_y[of 1 0 f 0 1]
  by (simp add: biv_monom_def monom_0 one_pCons smult_1_left; simp only: crossing_inner_unit
      smult_1_left)
 have evaluated: "biv_univariate_eval(f * pderiv g - [:of_nat a:] * g * pderiv f)?Y = 
 ?V * ?U' - biv_monom(of_nat a)0 0 * ?U * ?V'"
  by (simp add: biv_univariate_eval_diff biv_univariate_eval_mult biv_univariate_eval_smult
      mult.assoc)
 have scaled: "(?X * ?Y) * biv_poisson(?A * ?U)(?X * ?V) = 
 (?X * ?Y) * (?A * biv_univariate_eval(f * pderiv g - [:of_nat a:] * g * pderiv f)?Y)"
  by (simp only: xy_mul_poisson rx ry fx fy evaluated) (simp add: algebra_simps)
 show ?thesis using scaled by simp
qed

lemma horizontal_poisson_implies_scalar:
 fixes g f::"complex poly" and a::nat
 assumes bracket: "biv_poisson(biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1))
 (biv_monom 1 1 0 * biv_univariate_eval f(biv_monom 1 0 1)) = biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)"
 shows "f * pderiv g - [:of_nat a:] * pderiv f * g = g"
proof -
 have equal:
   "biv_univariate_eval(f * pderiv g - [:of_nat a:] * g * pderiv f)(biv_monom 1 0 1) = biv_univariate_eval g(biv_monom 1 0 1)"
 proof -
   have expanded: "biv_monom 1 a 0 * biv_univariate_eval(f * pderiv g - [:of_nat a:] * g * pderiv f)(biv_monom 1 0 1) = 
     biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)"
     using bracket by (simp only: horizontal_poisson_formula)
   have nonzero_monom: "(biv_monom 1 a 0::complex bivariate)\<noteq>0" by simp
   show ?thesis using expanded by (simp only: mult_left_cancel[OF nonzero_monom])
 qed
 have "f * pderiv g - [:of_nat a:] * g * pderiv f = g"
  by (rule crossing_substitution_injective[OF zero_less_one equal])
 then show ?thesis by (simp add: mult_ac)
qed

lemma horizontal_counterexample_scalar_of_GGV:
 fixes P Q::"complex poly_operator"
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q"
 shows "\<exists>mu::complex. \<exists>k a::nat. \<exists>g f::complex poly.
 mu\<noteq>0 \<and> 2\<le>k \<and> g\<noteq>0 \<and>
 leading_form 1 0 P = [:[:mu:]:] * (biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)) ^ k \<and>
 f * pderiv g - [:of_nat a:] * pderiv f * g = g"
proof -
 have companion: GGVCompanionInput using inputs unfolding GGVInputs_def by blast
 have dir: "is_direction 1 0" by (simp add: is_direction_def)
 note input_all = companion[unfolded GGVCompanionInput_def]
 note input_pair = mp[OF spec[OF spec[OF input_all, of P], of Q] pair]
 note input_direction = mp[OF spec[OF spec[OF input_pair, of "1::int"], of "0::int"] dir]
 obtain mu k R F m where mu: "mu\<noteq>0" and k: "2\<le>k" and R: "R\<noteq>0"
 and Rhom: "weighted_homogeneous 1 0 m R" and Fhom: "weighted_homogeneous 1 0 1 F"
 and face: "leading_form 1 0 P = [:[:mu:]:] * R ^ k" and bracket: "biv_poisson R F = R"
 using input_direction by (simp only: add_0_right; blast)
 obtain a g where g: "g\<noteq>0" and Rshape: "R = biv_monom 1 a 0 * biv_univariate_eval g(biv_monom 1 0 1)"
  using horizontal_nonzero_homogeneous_shape[OF R Rhom] by blast
 have Fhom_cast: "weighted_homogeneous 1 0 (int 1) F" using Fhom by simp
 obtain f where Fshape: "F = biv_monom 1 1 0 * biv_univariate_eval f(biv_monom 1 0 1)"
   using horizontal_homogeneous_shape[where a=1, OF Fhom_cast] by blast
 have scalar: "f * pderiv g - [:of_nat a:] * pderiv f * g = g"
  by (rule horizontal_poisson_implies_scalar) (use bracket in \<open>simp only: Rshape Fshape\<close>)
 show ?thesis using mu k g face Rshape scalar by blast
qed

section \<open>Horizontal Square\<close>

lemma square_factor_of_all_roots_double:
 fixes g::"complex poly"
 assumes g: "g\<noteq>0" and double: "\<And>beta. poly g beta=0 \<Longrightarrow> rootMultiplicity beta g=2"
 shows "\<exists>h. h=(\<Prod>beta\<in>set_mset(proots g). [:-beta,1:]) \<and>
   g=[:lead_coeff g:]*h^2 \<and> lead_coeff h=1"
proof -
 let ?S="set_mset(proots g)"
 let ?h="\<Prod>beta\<in>?S. [:-beta,1:]"
 have monic: "lead_coeff ?h=1" by (simp add: lead_coeff_prod)
 have product: "(\<Prod>beta\<in>?S. [:-beta,1:]^count(proots g)beta)=?h^2"
 proof -
   have counts: "count(proots g)beta=2" if "beta\<in>?S" for beta
     using double g that by (simp add: rootMultiplicity_eq_count_proots)
   show ?thesis by (simp only: prod_power_distrib; rule prod.cong) (simp, use counts in simp)
 qed
 have factor: "g=[:lead_coeff g:]*?h^2"
   using complex_poly_decompose_multiset[of g]
   by (simp only: image_prod_mset_multiplicity product; simp)
 show ?thesis using factor monic by blast
qed

lemma root_product_dvd_companion:
 fixes g f::"complex poly"
 assumes g: "g\<noteq>0" and roots: "\<And>beta. poly g beta=0 \<Longrightarrow> poly f beta=0"
 shows "(\<Prod>beta\<in>set_mset(proots g). [:-beta,1:]) dvd f"
proof (cases "f=0")
 case True then show ?thesis by simp
next
 case False
 let ?S="set_mset(proots g)" let ?h="\<Prod>beta\<in>?S. [:-beta,1:]"
 have hnz: "?h\<noteq>0" by simp
 have counts: "rootMultiplicity z ?h=(if z\<in>?S then 1 else 0)" for z
   by (simp add: rootMultiplicity_eq_count_proots proots_prod sum.delta)
 have bound: "rootMultiplicity z ?h\<le>rootMultiplicity z f" for z
 proof -
   have positive: "z\<in>?S \<Longrightarrow> 0<rootMultiplicity z f"
     using roots g False order_gt_0_iff[OF False]
       by (auto simp: rootMultiplicity_eq_order[OF False])
   show ?thesis using positive by (simp only: counts; split if_splits; arith)
 qed
 show ?thesis by (rule dvd_of_forall_rootMultiplicity_le[OF hnz bound])
qed

lemma HorizComp_square_reduces_wronskian:
 fixes g f h kappa::"complex poly" and c::complex
 assumes comp: "HorizComp 1 g f" and c: "c\<noteq>0" and h: "h\<noteq>0"
 and g: "g=[:c:]*h^2" and f: "f=h*kappa"
 shows "kappa*pderiv h-h*pderiv kappa=1"
proof -
 have derivative_g: "pderiv g=[:c:]*(pderiv h*h+h*pderiv h)"
   by (simp only: g power2_eq_square pderiv_mult; simp add: pderiv_pCons)
 have derivative_f: "pderiv f=pderiv h*kappa+h*pderiv kappa"
   by (simp only: f pderiv_mult; simp only: add.commute mult.commute)
 have transform: "f*pderiv g-pderiv f*g=
   ([:c:]*h^2)*(kappa*pderiv h-h*pderiv kappa)"
   by (simp only: derivative_g derivative_f; simp only: g f power2_eq_square;
       Groebner_Basis.algebra)
 have unity: "([:of_nat(1::nat):]::complex poly)=1" by (simp add: one_pCons)
 have raw: "f*pderiv g-pderiv f*g=g"
   using comp by (simp only: HorizComp_def unity mult_1_left)
 have eq: "([:c:]*h^2)*(kappa*pderiv h-h*pderiv kappa)=([:c:]*h^2)*1"
 proof -
   have "([:c:]*h^2)*(kappa*pderiv h-h*pderiv kappa)=f*pderiv g-pderiv f*g"
     by (rule transform[symmetric])
   also have "...=g" by (rule raw)
   also have "...=[:c:]*h^2" by (rule g)
   also have "...=([:c:]*h^2)*1" by (simp only: mult_1_right)
   finally show ?thesis .
 qed
 have nonzero: "[:c:]*h^2\<noteq>0" using c h by simp
 show ?thesis using eq by (simp only: mult_left_cancel[OF nonzero])
qed

lemma native_horizontal_wronskian_coeff_top:
 fixes h kappa::"complex poly"
 assumes h: "0<degree h"
 shows "coeff(kappa*pderiv h-h*pderiv kappa)((degree h-1)+degree kappa)=
   (of_nat(degree h)-of_nat(degree kappa))*lead_coeff kappa*lead_coeff h"
proof -
 let ?e="degree h" let ?L="degree kappa"
 have one: "coeff(kappa*pderiv h)((?e-1)+?L)=coeff kappa ?L*coeff(pderiv h)(?e-1)"
   by (simp only: add.commute; rule coeff_mult_of_degree_le) (simp_all add: degree_pderiv)
 have dh: "coeff(pderiv h)(?e-1) = of_nat ?e*coeff h ?e" using h by (simp add: coeff_pderiv)
 show ?thesis
 proof (cases "?L=0")
   case True
   have dk: "pderiv kappa=0" using True by (simp add: pderiv_eq_0_iff)
   show ?thesis
     by (simp only: coeff_diff one; simp only: dh dk mult_zero_right coeff_0 diff_zero True of_nat_0
     ; Groebner_Basis.algebra)
 next
   case False
   have index: "(?e-1)+?L=?e+(?L-1)" using h False by arith
   have two: "coeff(h*pderiv kappa)((?e-1)+?L)=coeff h ?e*coeff(pderiv kappa)(?L-1)"
     by (simp only: index; rule coeff_mult_of_degree_le) (simp_all add: degree_pderiv)
   have dk: "coeff(pderiv kappa)(?L-1) = of_nat ?L*coeff kappa ?L"
     using False by (simp add: coeff_pderiv)
   show ?thesis by (simp only: coeff_diff one two dh dk; Groebner_Basis.algebra)
 qed
qed

lemma native_horizontal_wronskian_equal_degrees:
 fixes h kappa::"complex poly"
 assumes positive: "0<degree h" and index: "0<(degree h-1)+degree kappa"
 and wronskian: "kappa*pderiv h-h*pderiv kappa=1"
 shows "degree h=degree kappa"
proof -
 have hnz: "h\<noteq>0" using positive by auto
 have knz: "kappa\<noteq>0" using wronskian by auto
 have index_nonzero: "(degree h-1)+degree kappa\<noteq>0" using index by arith
 have constant_coeff: "coeff(1::complex poly)((degree h-1)+degree kappa)=0"
   using index_nonzero by simp
 have top: "coeff(kappa*pderiv h-h*pderiv kappa)((degree h-1)+degree kappa)=
   (of_nat(degree h)-of_nat(degree kappa))*lead_coeff kappa*lead_coeff h"
   by (rule native_horizontal_wronskian_coeff_top[OF positive])
 have eq: "(of_nat(degree h)-of_nat(degree kappa))*lead_coeff kappa*lead_coeff h=0"
 proof -
   have "(of_nat(degree h)-of_nat(degree kappa))*lead_coeff kappa*lead_coeff h=
     coeff(kappa*pderiv h-h*pderiv kappa)((degree h-1)+degree kappa)" by (rule top[symmetric])
   also have "...=coeff(1::complex poly)((degree h-1)+degree kappa)" by (simp only: wronskian)
   also have "...=0" by (rule constant_coeff)
   finally show ?thesis .
 qed
 have cast: "(of_nat(degree h)::complex) = of_nat(degree kappa)" using eq hnz knz by auto
 show ?thesis using cast by simp
qed

lemma degree_one_of_constant_wronskian:
 fixes h kappa::"complex poly"
 assumes monic: "lead_coeff h=1" and positive: "0<degree h"
 and wronskian: "kappa*pderiv h-h*pderiv kappa=1"
 shows "degree h=1"
proof (rule ccontr)
 assume "degree h\<noteq>1"
 then have large: "2\<le>degree h" using positive by arith
 have index: "0<(degree h-1)+degree kappa" using large by arith
 have equal: "degree h=degree kappa"
   by (rule native_horizontal_wronskian_equal_degrees[OF positive index wronskian])
 let ?q="kappa-smult (lead_coeff kappa) h"
 have lower: "degree ?q<degree h"
 proof (rule degree_lessI)
   show "?q\<noteq>0 \<or> 0<degree h" using positive by simp
   show "\<forall>n\<ge>degree h. coeff ?q n=0"
   proof (intro allI impI)
     fix n assume n: "degree h\<le>n"
     show "coeff ?q n=0"
     proof (cases "n=degree h")
       case True show ?thesis using monic equal by (simp add: True)
     next
       case False
       have beyond: "degree h<n" using n False by arith
       show ?thesis by (simp add: coeff_eq_0 beyond equal[symmetric])
     qed
   qed
 qed
 have scalar_as_product: "smult a p=[:a:]*p" for a::complex and p::"complex poly" by simp
 have algebra_eq: "?q*pderiv h-h*pderiv ?q=kappa*pderiv h-h*pderiv kappa"
   by (simp only: pderiv_diff pderiv_smult; simp only: scalar_as_product; Groebner_Basis.algebra)
 have wronskian_q: "?q*pderiv h-h*pderiv ?q=1" by (simp only: algebra_eq wronskian)
 have qindex: "0<(degree h-1)+degree ?q" using large by arith
 have qe: "degree h=degree ?q"
   by (rule native_horizontal_wronskian_equal_degrees[OF positive qindex wronskian_q])
 show False using lower qe by arith
qed

lemma HorizComp_mass_six_square_linear:
 assumes comp: "HorizComp 1 g f" and g: "0<degree g"
 and zero: "rootMultiplicity 0 g<1" and terms: "termCount(g^2)\<le>6"
 shows "\<exists>h. lead_coeff h=1 \<and> degree h=1 \<and> g=[:lead_coeff g:]*h^2"
proof -
 have gnz: "g\<noteq>0" using g by auto
 obtain h where hproduct: "h=(\<Prod>beta\<in>set_mset(proots g). [:-beta,1:])"
   and square: "g=[:lead_coeff g:]*h^2" and monic: "lead_coeff h=1"
   using square_factor_of_all_roots_double[OF gnz] HorizComp_all_roots_double[OF comp g zero terms]
     by blast
 have roots: "poly f beta=0" if "poly g beta=0" for beta
   using HorizComp_root_slope[OF comp gnz that] by blast
 have divides: "h dvd f" by (simp only: hproduct; rule root_product_dvd_companion[OF gnz roots])
 obtain kappa where f: "f=h*kappa" using divides unfolding dvd_def by blast
 have hnz: "h\<noteq>0" using monic by auto
 have coefficient: "lead_coeff g\<noteq>0" using gnz by simp
 have degree_square: "degree g=2*degree h"
 proof -
   have "degree g=degree([:lead_coeff g:]*h^2)" by (rule arg_cong[OF square])
   also have "...=2*degree h" by (simp add: degree_mult_eq degree_power_eq hnz coefficient gnz)
   finally show ?thesis .
 qed
 have positive: "0<degree h" using g degree_square by arith
 have wronskian: "kappa*pderiv h-h*pderiv kappa=1"
   by (rule HorizComp_square_reduces_wronskian[OF comp coefficient hnz square f])
 have degree: "degree h=1" by (rule degree_one_of_constant_wronskian[OF monic positive wronskian])
 show ?thesis using monic degree square by blast
qed

lemma HorizComp_mass_six_quadratic:
 assumes comp: "HorizComp 1 g f" and g: "0<degree g"
 and zero: "rootMultiplicity 0 g<1" and terms: "termCount(g^2)\<le>6"
 shows "\<exists>c beta. c\<noteq>0 \<and> beta\<noteq>0 \<and> g=[:c:]*[:-beta,1:]^2"
proof -
 obtain h where monic: "lead_coeff h=1" and degree: "degree h=1" and square: "g=[:lead_coeff g:]*h^2"
   using HorizComp_mass_six_square_linear[OF comp g zero terms] by blast
 have shape: "h=[:coeff h 0,1:]"
 proof (rule poly_eqI)
   fix n
   show "coeff h n=coeff [:coeff h 0,1:] n"
   proof (cases n)
     case 0 then show ?thesis by simp
   next
     case (Suc m)
     show ?thesis using degree monic by (cases m) (simp_all add: Suc coeff_eq_0)
   qed
 qed
 let ?beta="-coeff h 0"
 have gnz: "g\<noteq>0" using g by auto
 have coefficient: "lead_coeff g\<noteq>0" using gnz by simp
 have beta: "?beta\<noteq>0"
 proof
   assume beta_zero: "?beta=0"
   have coefficient_zero: "coeff h 0=0" using beta_zero by simp
   have hzero: "poly h 0=0"
     using arg_cong[where f="\<lambda>p. poly p 0", OF shape] coefficient_zero by simp
   have root: "poly g 0=0"
     using arg_cong[where f="\<lambda>p. poly p 0", OF square] by (simp add: hzero)
   have order_positive: "0 < order (0::complex) g" by (rule iffD2[OF order_gt_0_iff[OF gnz] root])
   have positive: "0<rootMultiplicity 0 g" using order_positive
     by (simp only: rootMultiplicity_eq_order[OF gnz])
   show False using positive zero by arith
 qed
 have hshape: "h=[:-?beta,1:]" by (simp only: minus_minus) (rule shape)
 have powered: "h^2=[:-?beta,1:]^2" by (rule arg_cong[where f="\<lambda>p. p^2", OF hshape])
 have scaled: "[:lead_coeff g:]*h^2=[:lead_coeff g:]*[:-?beta,1:]^2"
   by (rule arg_cong[where f="\<lambda>p. [:lead_coeff g:]*p", OF powered])
 have representation: "g=[:lead_coeff g:]*[:-?beta,1:]^2" by (rule trans[OF square scaled])
 show ?thesis by (rule exI[of _ "lead_coeff g"], rule exI[of _ "?beta"])
   (rule conjI[OF coefficient conjI[OF beta representation]])
qed

section \<open>Small Crossing Data Carrier\<close>

text \<open>Data carrier bundling the parameters of a small-degree crossing
configuration together with its minimality and degree-transport invariants.\<close>

record ggv_crossing_configuration =
 ggv_left :: "complex poly_operator"
 ggv_right :: "complex poly_operator"
 ggv_rho :: "nat"
 ggv_s :: "nat"
 ggv_d :: "nat"
 ggv_n :: "nat"
 ggv_u :: "nat"
 ggv_v :: "nat"
 ggv_r :: "nat"
 ggv_t :: "nat"
 ggv_h :: "nat"
 ggv_f1 :: "nat"
 ggv_f2 :: "nat"
 ggv_root :: "complex bivariate"
 ggv_companion :: "complex bivariate"
 ggv_nu :: "complex"
 ggv_mu :: "complex"
 ggv_weight :: "int"

definition ggv_small_degree_crossing_data :: "complex poly_operator\<Rightarrow>complex poly_operator\<Rightarrow>ggv_crossing_configuration\<Rightarrow>bool" where
 "ggv_small_degree_crossing_data = (\<lambda>(P::complex poly_operator) (Q::complex poly_operator) (H::ggv_crossing_configuration).
 is_degree_minimal_counterexample_pair (ggv_left H)(ggv_right H) \<and>
 total_degree(ggv_left H)=total_degree P \<and>
 total_degree(ggv_right H)=total_degree Q \<and>
 0<ggv_rho H \<and>
 0<ggv_s H \<and>
 is_direction(int(ggv_rho H))(-int(ggv_s H)) \<and>
 in_direction(int(ggv_rho H))(-int(ggv_s H))(ggv_left H) \<and>
 in_direction(int(ggv_rho H))(-int(ggv_s H))(ggv_right H) \<and>
 1<ggv_d H \<and>
 1<ggv_n H \<and>
 coprime(ggv_d H)(ggv_n H) \<and>
 ggv_root H\<noteq>0 \<and>
 ggv_nu H\<noteq>0 \<and>
 ggv_mu H\<noteq>0 \<and>
 weighted_homogeneous(int(ggv_rho H))(-int(ggv_s H))(ggv_weight H)(ggv_root H) \<and>
 leading_form(int(ggv_rho H))(-int(ggv_s H))(ggv_left H)=[:[:ggv_nu H:]:]*(ggv_root H)^(ggv_d H) \<and>
 leading_form(int(ggv_rho H))(-int(ggv_s H))(ggv_right H)=[:[:ggv_mu H:]:]*(ggv_root H)^(ggv_n H) \<and>
 v_degree(int(ggv_rho H))(-int(ggv_s H))(ggv_left H)=int(ggv_d H)*ggv_weight H \<and>
 (ggv_u H,ggv_v H)\<in>biv_support(ggv_root H) \<and>
 (ggv_r H,ggv_t H)\<in>biv_support(ggv_root H) \<and>
 (\<forall>e\<in>biv_support(ggv_root H). fst e\<le>ggv_u H) \<and>
 (\<forall>e\<in>biv_support(ggv_root H). ggv_r H\<le>fst e) \<and>
 ggv_t H<ggv_r H \<and>
 ggv_u H<ggv_v H \<and>
 ggv_r H<ggv_u H \<and>
 ggv_u H+ggv_v H\<le>15 \<and>
 weighted_homogeneous(int(ggv_rho H))(-int(ggv_s H))(int(ggv_rho H)-int(ggv_s H))(ggv_companion H) \<and>
 biv_poisson(ggv_root H)(ggv_companion H)=ggv_root H \<and>
 (1,1)\<in>biv_support(ggv_companion H) \<and>
 (ggv_f1 H,ggv_f2 H)\<in>biv_support(ggv_companion H) \<and>
 (\<forall>e\<in>biv_support(ggv_companion H). fst e\<le>ggv_f1 H) \<and>
 2\<le>ggv_f1 H \<and>
 ggv_f1 H*ggv_v H=ggv_f2 H*ggv_u H \<and>
 gcd(ggv_f1 H-1)(ggv_f2 H-1)=1 \<and>
 2\<le>ggv_h H \<and>
 ggv_t H\<le>ggv_h H \<and>
 ggv_v H=ggv_t H+ggv_rho H*ggv_h H \<and>
 ggv_rho H*ggv_r H+(ggv_h H-ggv_t H)*ggv_s H=ggv_rho H*ggv_h H-1)"

section \<open>Small Companion Support\<close>

text \<open>Support restrictions on the homogeneous companion associated with a
small-degree crossing configuration.\<close>

lemma companion_weight_lattice:
 fixes rho s i j::nat
 assumes s: "0<s" and direction: "s<rho" and primitive: "coprime rho s"
   and weight: "int rho*int i-int s*int j=int rho-int s"
 shows "\<exists>k::nat. i=1+s*k \<and> j=1+rho*k"
proof -
 have rho: "0<rho" using s direction by arith
 have i: "1\<le>i"
 proof (rule ccontr)
  assume "\<not>1\<le>i"
  then have zero: "i=0" by arith
  have nonnegative: "0\<le>int s*int j" by simp
  have positive: "0<int rho-int s" using direction by simp
  show False using weight nonnegative positive by (simp add: zero; arith)
 qed
 have equation: "int rho*int i-int s*int j=int rho*int 1-int s*int 1"
  using weight by simp
 show ?thesis by (rule crossing_weight_lattice[OF s rho primitive i equation])
qed

lemma companion_support_lattice:
 fixes F::"complex bivariate" and rho s::nat
 assumes s: "0<s" and direction: "s<rho" and primitive: "coprime rho s"
   and homogeneous: "weighted_homogeneous(int rho)(-int s)(int rho-int s) F"
 shows "\<forall>e\<in>biv_support F. \<exists>k::nat. e=(1+s*k,1+rho*k)"
proof (intro ballI)
 fix e assume e: "e\<in>biv_support F"
 have weight: "int rho*int(fst e)-int s*int(snd e)=int rho-int s"
  using homogeneous e by (simp add: weighted_homogeneous_def pair_weight_def mult.commute)
 obtain k where first: "fst e=1+s*k" and second: "snd e=1+rho*k"
  using companion_weight_lattice[where rho=rho and s=s and i="fst e" and j="snd e", OF s direction primitive weight]
    by blast
 show "\<exists>k::nat. e=(1+s*k,1+rho*k)" using first second by (auto simp: prod_eq_iff)
qed

lemma companion_homogeneous_shape:
 fixes F::"complex bivariate" and rho s::nat
 assumes s: "0<s" and direction: "s<rho" and primitive: "coprime rho s"
   and homogeneous: "weighted_homogeneous(int rho)(-int s)(int rho-int s) F"
 shows "\<exists>f::complex poly. F=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 s rho)"
proof -
 let ?S = "biv_support F"
 let ?tau = "\<lambda>d. SOME k::nat. d=(1+s*k,1+rho*k)"
 have ray: "\<forall>d\<in>?S. \<exists>k::nat. d=(1+s*k,1+rho*k)"
  by (rule companion_support_lattice[where F=F and rho=rho and s=s, OF s direction primitive homogeneous])
 have tau: "\<And>d. d\<in>?S \<Longrightarrow> d=(1+s*?tau d,1+rho*?tau d)"
  by (rule someI_ex) (use ray in blast)
 let ?f = "\<Sum>d\<in>?S. monom (biv_coeff F(fst d)(snd d)) (?tau d)"
 have terms: "\<And>d. d\<in>?S \<Longrightarrow>
  biv_monom (biv_coeff F(fst d)(snd d))(fst d)(snd d)=
  biv_monom 1 1 1*biv_univariate_eval (monom (biv_coeff F(fst d)(snd d)) (?tau d)) (biv_monom 1 s rho)"
 proof -
  fix d assume d: "d\<in>?S"
  have first: "fst d=1+s*?tau d"
   using arg_cong[where f=fst, OF tau[OF d]] by (simp only: fst_conv)
  have second: "snd d=1+rho*?tau d"
   using arg_cong[where f=snd, OF tau[OF d]] by (simp only: snd_conv)
  show "biv_monom (biv_coeff F(fst d)(snd d))(fst d)(snd d)=
   biv_monom 1 1 1*biv_univariate_eval (monom (biv_coeff F(fst d)(snd d)) (?tau d)) (biv_monom 1 s rho)"
   by (simp only: biv_univariate_eval_monom crossing_base_monomial first second)
 qed
 have "F=(\<Sum>d\<in>?S. biv_monom (biv_coeff F(fst d)(snd d))(fst d)(snd d))"
  using biv_reconstruct[of F] by simp
 also have "\<dots>=(\<Sum>d\<in>?S. biv_monom 1 1 1*biv_univariate_eval (monom (biv_coeff F(fst d)(snd d)) (?tau d)) (biv_monom 1 s rho))"
  by (rule sum.cong) (use terms in auto)
 also have "\<dots>=biv_monom 1 1 1*biv_univariate_eval ?f (biv_monom 1 s rho)"
  by (simp add: biv_univariate_eval_sum sum_distrib_left)
 finally show ?thesis by blast
qed

lemma smallDegreeCrossing_companion_endpoint:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "ggv_f1 H=ggv_s H+1 \<and> ggv_f2 H=ggv_rho H+1"
proof -
 have direction: "is_direction(int(ggv_rho H))(-int(ggv_s H))"
  and bound: "2\<le>ggv_f1 H"
  and homogeneous:
    "weighted_homogeneous(int(ggv_rho H))(-int(ggv_s H))(int(ggv_rho H)-int(ggv_s H))(ggv_companion H)"
  and base: "(1,1)\<in>biv_support(ggv_companion H)"
  and endpt: "(ggv_f1 H,ggv_f2 H)\<in>biv_support(ggv_companion H)"
  and primitive: "gcd(ggv_f1 H-1)(ggv_f2 H-1)=1"
  using data unfolding ggv_small_degree_crossing_data_def by blast+
 have normalized: "ggv_rho H=ggv_f2 H-1 \<and> ggv_s H=ggv_f1 H-1"
  using companion_support_recovers_primitive_direction[OF direction bound homogeneous base endpt]
    primitive
    by simp
 have positive: "0<ggv_rho H" using data unfolding ggv_small_degree_crossing_data_def by blast
 show ?thesis using normalized positive bound by arith
qed

lemma smallDegreeCrossing_companion_support:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "biv_support(ggv_companion H)={(1,1),(ggv_s H+1,ggv_rho H+1)}"
proof -
 have endpoint: "ggv_f1 H=ggv_s H+1 \<and> ggv_f2 H=ggv_rho H+1"
  by (rule smallDegreeCrossing_companion_endpoint[OF data])
 have s: "0<ggv_s H" and direction: "is_direction(int(ggv_rho H))(-int(ggv_s H))"
  and homogeneous:
    "weighted_homogeneous(int(ggv_rho H))(-int(ggv_s H))(int(ggv_rho H)-int(ggv_s H))(ggv_companion H)"
  and base: "(1,1)\<in>biv_support(ggv_companion H)"
  and endpt: "(ggv_f1 H,ggv_f2 H)\<in>biv_support(ggv_companion H)"
  and maximal: "\<forall>e\<in>biv_support(ggv_companion H). fst e\<le>ggv_f1 H"
  using data unfolding ggv_small_degree_crossing_data_def by blast+
 have strict: "ggv_s H<ggv_rho H" using direction by (simp add: is_direction_def)
 have primitive: "coprime(ggv_rho H)(ggv_s H)"
  using direction by (simp add: is_direction_def coprime_iff_gcd_eq_1)
 show ?thesis
 proof (rule Set.set_eqI)
  fix e
  show "e\<in>biv_support(ggv_companion H) \<longleftrightarrow> e\<in>{(1,1),(ggv_s H+1,ggv_rho H+1)}"
  proof
   assume member: "e\<in>biv_support(ggv_companion H)"
   obtain k where shape: "e=(1+ggv_s H*k,1+ggv_rho H*k)"
    using companion_support_lattice[OF s strict primitive homogeneous] member by blast
   have bound_e: "fst e\<le>ggv_f1 H" by (rule bspec[OF maximal member])
   have product: "ggv_s H*k\<le>ggv_s H"
     using bound_e by (simp only: shape fst_conv conjunct1[OF endpoint]; arith)
   have small: "k\<le>1" using product s by (simp add: mult_le_cancel1)
   have cases: "k=0 \<or> k=1" using small by arith
   show "e\<in>{(1,1),(ggv_s H+1,ggv_rho H+1)}" using shape cases by auto
  next
   assume "e\<in>{(1,1),(ggv_s H+1,ggv_rho H+1)}"
   then show "e\<in>biv_support(ggv_companion H)" using base endpt endpoint by auto
  qed
 qed
qed

lemma biv_degree_eq_of_occupied_max_y:
 fixes F::"complex bivariate"
 assumes endpt: "(a,b)\<in>biv_support F"
   and bound: "\<And>e. e\<in>biv_support F \<Longrightarrow> snd e\<le>b"
 shows "degree F=b"
proof (rule antisym)
 show "degree F\<le>b"
 proof (rule degree_le, intro allI impI)
  fix j assume j: "b<j"
  show "coeff F j=0"
  proof (rule poly_eqI)
   fix i
   have "(i,j)\<notin>biv_support F" using bound j by force
   then show "coeff(coeff F j)i=coeff 0 i" by (simp add: biv_support_def biv_coeff_def)
  qed
 qed
 have "coeff F b\<noteq>0" using endpt by (auto simp: biv_support_def biv_coeff_def)
 then show "b\<le>degree F" by (rule le_degree)
qed

lemma smallDegreeCrossing_companion_degreeOf_Y:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "degree(ggv_companion H)=ggv_rho H+1"
proof -
 have support: "biv_support(ggv_companion H)={(1,1),(ggv_s H+1,ggv_rho H+1)}"
  by (rule smallDegreeCrossing_companion_support[OF data])
 show ?thesis by (rule biv_degree_eq_of_occupied_max_y[where a="ggv_s H+1"]) (auto simp: support)
qed


lemma small_crossing_companion_linear_shape:
 fixes P Q::"complex poly_operator"
 assumes data: "ggv_small_degree_crossing_data P Q H"
 shows "\<exists>f::complex poly. poly f 0\<noteq>0 \<and> degree f=1 \<and>
 ggv_companion H=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H))"
proof -
 let ?F = "ggv_companion H"
 let ?s = "ggv_s H" let ?rho = "ggv_rho H"
 let ?c = "biv_coeff ?F 1 1" let ?d = "biv_coeff ?F (?s+1)(?rho+1)"
 let ?f = "[:?c,?d:]"
 have rho: "0<?rho" using data unfolding ggv_small_degree_crossing_data_def by blast
 have support: "biv_support ?F={(1,1),(?s+1,?rho+1)}"
  by (rule smallDegreeCrossing_companion_support[OF data])
 have different: "(1,1)\<noteq>(?s+1,?rho+1)" using rho by auto
 have base: "(1,1)\<in>biv_support ?F" and endpt: "(?s+1,?rho+1)\<in>biv_support ?F"
   by (simp_all add: support)
 have c: "?c\<noteq>0" and d: "?d\<noteq>0" using base endpt by (simp_all add: biv_support_def)
 have reconstruction: "?F=biv_monom ?c 1 1+biv_monom ?d (?s+1)(?rho+1)"
 proof -
  let ?term="\<lambda>u. biv_monom (biv_coeff ?F (fst u) (snd u)) (fst u) (snd u)"
  have not_member: "(1,1)\<notin>{(?s+1,?rho+1)}" using different by simp
  have singleton: "(\<Sum>u\<in>{(?s+1,?rho+1)}. ?term u)=?term (?s+1,?rho+1)" by simp
  have finite_second: "finite {(?s+1,?rho+1)}" by simp
  have expansion: "(\<Sum>u\<in>{(1,1),(?s+1,?rho+1)}. ?term u)=
      ?term (1,1)+?term (?s+1,?rho+1)"
    using sum.insert[OF finite_second not_member, of ?term] by (simp only: singleton)
  have full: "?F=(\<Sum>u\<in>{(1,1),(?s+1,?rho+1)}. ?term u)"
    using biv_reconstruct[of ?F, symmetric] by (simp only: support)
  show ?thesis using trans[OF full expansion] by (simp only: fst_conv snd_conv)
 qed
 have evaluated: "biv_monom 1 1 1*biv_univariate_eval ?f (biv_monom 1 ?s ?rho)=
  biv_monom ?c 1 1+biv_monom ?d (?s+1)(?rho+1)"
  by (simp add: biv_univariate_eval_pCons biv_mult_monom algebra_simps)
 have degree: "degree ?f=1" using d by simp
 have constant_term: "poly ?f 0\<noteq>0" using c by simp
 show ?thesis by (intro exI[of _ ?f]) (use constant_term degree reconstruction evaluated in auto)
qed

lemma smallDegreeCrossing_scalar_companion_degree:
 fixes P Q::"complex poly_operator"
 fixes f::"complex poly"
 assumes data: "ggv_small_degree_crossing_data P Q H" and f0: "poly f 0\<noteq>0"
   and shape:
     "ggv_companion H=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H))"
 shows "degree f=1"
proof -
 obtain g where degree: "degree g=1" and gshape:
  "ggv_companion H=biv_monom 1 1 1*biv_univariate_eval g (biv_monom 1 (ggv_s H)(ggv_rho H))"
  using small_crossing_companion_linear_shape[OF data] by blast
 have equal: "biv_univariate_eval f (biv_monom 1 (ggv_s H)(ggv_rho H))=
  biv_univariate_eval g (biv_monom 1 (ggv_s H)(ggv_rho H))"
  using shape gshape by simp
 have rho: "0<ggv_rho H" using data unfolding ggv_small_degree_crossing_data_def by blast
 have "f=g" by (rule crossing_substitution_injective[OF rho equal])
 then show ?thesis using degree by simp
qed

section \<open>Crossing Scalar Reduction\<close>

lemma crossing_homogeneous_companion_scalar:
 fixes R F::"complex bivariate" and rho s::nat and m::int
 assumes s: "0 < s" and direction: "s < rho" and primitive: "coprime rho s" and R: "R\<noteq>0"
 and Rhom: "weighted_homogeneous(int rho)( - int s)m R"
 and Fhom: "weighted_homogeneous(int rho)( - int s)(int rho - int s) F"
 and bracket: "biv_poisson R F = R"
 shows "\<exists>a b::nat. \<exists>c::complex. \<exists>p f::complex poly.
 c\<noteq>0 \<and> coeff p 0 = 1 \<and>
 (\<forall>e\<in>biv_support R. \<exists>k::nat. e = (a + s * k,b + rho * k)) \<and>
 R = biv_monom c 0 0 * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)) \<and>
 F = biv_monom 1 1 1 * biv_univariate_eval f(biv_monom 1 s rho) \<and>
 [:of_nat rho - of_nat s:] * [:0,1:] * f * pderiv p - 
 (([:of_nat a - of_nat b:] * f + [:of_nat rho * of_nat a - of_nat s * of_nat b:] * [:0,1:] * pderiv f + 1) * p) = 0"
proof -
 have homogeneous: "\<And>e. e\<in>biv_support R \<Longrightarrow> pair_weight(int rho)( - int s)e = m"
  using Rhom unfolding weighted_homogeneous_def by blast
 obtain a b c p where c: "c\<noteq>0" and p0: "coeff p 0 = 1"
 and ray: "\<forall>e\<in>biv_support R. \<exists>k::nat. e = (a + s * k,b + rho * k)"
 and Rshape: "R = biv_monom c 0 0 * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho))"
 using crossing_base_normalized_shape[OF s direction primitive R homogeneous] by blast
 obtain f where Fshape: "F = biv_monom 1 1 1 * biv_univariate_eval f(biv_monom 1 s rho)"
  using companion_homogeneous_shape[OF s direction primitive Fhom] by blast
 have Rconst: "R = [:[:c:]:] * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho))"
  using Rshape by (simp only: biv_monom_def monom_0)
 have scaled: "[:[:c:]:] * biv_poisson(biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)) F = 
 [:[:c:]:] * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho))"
  using bracket by (simp only: Rconst biv_poisson_const_left)
 have constant_nz: "([:[:c:]:]::complex bivariate)\<noteq>0" using c by simp
 have unscaled: "biv_poisson(biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)) F = 
   biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)"
   using scaled by (simp only: mult_left_cancel[OF constant_nz])
 have normalized: "biv_poisson(biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho))
 (biv_monom 1 1 1 * biv_univariate_eval f(biv_monom 1 s rho)) = biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)"
  using unscaled by (simp only: Fshape)
 have rho: "0 < rho" using s direction by arith
 have scalar: "[:of_nat rho - of_nat s:] * [:0,1:] * f * pderiv p - 
 (([:of_nat a - of_nat b:] * f + [:of_nat rho * of_nat a - of_nat s * of_nat b:] * [:0,1:] * pderiv f + 1) * p) = 0"
  by (rule crossing_poisson_implies_scalar[OF rho normalized])
 show ?thesis using c p0 ray Rshape Fshape scalar by blast
qed

lemma crossing_ray_nonpos_of_base_le:
 assumes direction: "s < rho" and base: "a\<le>b"
 and ray: "\<forall>e\<in>biv_support(R::complex bivariate). \<exists>k::nat. e = (a + s * k,b + rho * k)"
 shows "\<forall>e\<in>biv_support R. pair_grade e\<le>0"
proof (intro ballI)
 fix e assume "e\<in>biv_support R"
 then obtain k where shape: "e = (a + s * k,b + rho * k)" using ray by blast
 have product: "s * k\<le>rho * k" by (rule mult_le_mono1) (use direction in arith)
 have natural_bound: "a + s * k\<le>b + rho * k" using product base by arith
 have integer_bound: "int(a + s * k)\<le>int(b + rho * k)"
   using natural_bound by (simp only: of_nat_le_iff)
 show "pair_grade e\<le>0"
   using integer_bound by (simp only: shape pair_grade_def fst_conv snd_conv; arith)
qed

lemma support_grade_nonpos_pow:
 fixes R::"complex bivariate"
 assumes nonpositive: "\<forall>e\<in>biv_support R. pair_grade e\<le>0"
 shows "\<forall>e\<in>biv_support(R ^ k). pair_grade e\<le>0"
proof -
 have bound: "\<And>e. e\<in>biv_support R \<Longrightarrow> pair_weight 1 ( - 1)e\<le>0"
  using nonpositive by (simp add: pair_weight_def pair_grade_def)
 have power: "\<And>e. e\<in>biv_support(R ^ k) \<Longrightarrow> pair_weight 1 ( - 1)e\<le>int k * 0"
  by (rule corner_support_weight_power[OF bound])
 show ?thesis using power by (simp add: pair_weight_def pair_grade_def)
qed

lemma crossing_base_a_gt_b_of_strict_face:
 fixes P::"complex poly_operator" and R::"complex bivariate" and mu::complex
 assumes mu: "mu\<noteq>0" and direction: "s < rho"
 and ray: "\<forall>e\<in>biv_support R. \<exists>k::nat. e = (a + s * k,b + rho * k)"
 and face: "leading_form(int rho)( - int s) P = [:[:mu:]:] * R ^ k"
 and crossing: "strict_crossing(int rho)( - int s) P"
 shows "b < a"
proof (rule ccontr)
 assume "\<not>b < a"
 then have base: "a\<le>b" by arith
 have nonpositive: "\<forall>e\<in>biv_support R. pair_grade e\<le>0"
   by (rule crossing_ray_nonpos_of_base_le[OF direction base ray])
 have powers: "\<forall>e\<in>biv_support(R ^ k). pair_grade e\<le>0"
   by (rule support_grade_nonpos_pow[OF nonpositive])
 obtain e where occupied: "e\<in>biv_support(leading_form(int rho)( - int s) P)" and positive: "0 < pair_grade e"
  using crossing unfolding strict_crossing_def by blast
 have member: "e\<in>biv_support(R ^ k)" using occupied mu
   by (auto simp: face biv_support_def biv_coeff_def)
 have bound: "pair_grade e\<le>0" by (rule bspec[OF powers member])
 show False using bound positive by arith
qed

lemma monomial_power_face_support_one:
 fixes mu::complex
 assumes mu: "mu\<noteq>0"
 shows "card(biv_support([:[:mu:]:] * (biv_monom 1 a b) ^ k)) = 1"
proof -
 have shape: "[:[:mu:]:] * (biv_monom 1 a b) ^ k = biv_monom mu (k * a)(k * b)"
  by (simp only: corner_biv_monom_power power_one)
    (simp add: biv_monom_def monom_0 mult_monom smult_monom)
 have support: "biv_support([:[:mu:]:] * (biv_monom 1 a b) ^ k) = {(k * a,k * b)}"
   by (simp only: shape weighted_support_monom[OF mu])
 show ?thesis by (simp only: support; simp)
qed

lemma strictCounterexample_crossing_scalar_of_GGV:
 fixes P Q::"complex poly_operator" and rho s::nat
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q"
 and s: "0 < s" and direction: "s < rho" and primitive: "coprime rho s"
 and dir: "is_direction(int rho)( - int s)" and crossing: "strict_crossing(int rho)( - int s) P"
 shows "\<exists>mu::complex. \<exists>k a b::nat. \<exists>p f::complex poly.
 mu\<noteq>0 \<and> 2\<le>k \<and> b < a \<and> coeff p 0 = 1 \<and> 0 < degree p \<and>
 leading_form(int rho)( - int s) P = [:[:mu:]:] * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)) ^ k \<and>
 [:of_nat rho - of_nat s:] * [:0,1:] * f * pderiv p - 
 (([:of_nat a - of_nat b:] * f + [:of_nat rho * of_nat a - of_nat s * of_nat b:] * [:0,1:] * pderiv f + 1) * p) = 0"
proof -
 have companion: GGVCompanionInput using inputs unfolding GGVInputs_def by blast
 note input_all = companion[unfolded GGVCompanionInput_def]
 note input_pair = mp[OF spec[OF spec[OF input_all, of P], of Q] pair]
 note input_direction = mp[OF spec[OF spec[OF input_pair, of "int rho"], of " - int s"] dir]
 obtain mu0 k R F m where mu0: "mu0\<noteq>0" and k: "2\<le>k" and R: "R\<noteq>0"
 and Rhom: "weighted_homogeneous(int rho)( - int s)m R"
 and Fhom: "weighted_homogeneous(int rho)( - int s)(int rho - int s)F"
 and face: "leading_form(int rho)( - int s)P = [:[:mu0:]:] * R ^ k"
 and bracket: "biv_poisson R F = R"
 using input_direction by (simp only: add_uminus_conv_diff; blast)
 obtain a b c p f where c: "c\<noteq>0" and p0: "coeff p 0 = 1"
 and ray: "\<forall>e\<in>biv_support R. \<exists>k::nat. e = (a + s * k,b + rho * k)"
 and shape: "R = biv_monom c 0 0 * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho))"
 and scalar: "[:of_nat rho - of_nat s:] * [:0,1:] * f * pderiv p - 
 (([:of_nat a - of_nat b:] * f + [:of_nat rho * of_nat a - of_nat s * of_nat b:] * [:0,1:] * pderiv f + 1) * p) = 0"
 using crossing_homogeneous_companion_scalar[OF s direction primitive R Rhom Fhom bracket] by blast
 have base: "b < a"
   by (rule crossing_base_a_gt_b_of_strict_face[OF mu0 direction ray face crossing])
 have mu: "mu0 * c ^ k\<noteq>0" using mu0 c by simp
 have newface:
   "leading_form(int rho)( - int s)P = [:[:mu0 * c ^ k:]:] * (biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)) ^ k"
 proof -
   let ?A="biv_monom 1 a b * biv_univariate_eval p(biv_monom 1 s rho)"
   have cpower: "(biv_monom c 0 0::complex bivariate) ^ k = biv_monom(c ^ k)0 0"
     by (simp only: corner_biv_monom_power mult_0_right)
   have combine: "[:[:mu0:]:] * (biv_monom(c ^ k)0 0::complex bivariate) = [:[:mu0 * c ^ k:]:]"
     by (simp add: biv_monom_def monom_0 mult_monom smult_monom)
   have "leading_form(int rho)( - int s)P = [:[:mu0:]:] * (biv_monom c 0 0 * ?A) ^ k"
     by (simp only: face shape)
   also have "... = ([:[:mu0:]:] * biv_monom(c ^ k)0 0) * ?A ^ k"
     by (simp only: power_mult_distrib cpower mult.assoc)
   also have "... = [:[:mu0 * c ^ k:]:] * ?A ^ k" by (simp only: combine)
   finally show ?thesis .
 qed
 have positive: "0 < degree p"
 proof (rule ccontr)
  assume "\<not>0 < degree p"
  then have degree: "degree p = 0" by arith
  obtain z where constant_poly: "p = [:z:]" using degree by (elim degree_eq_zeroE)
  have p: "p = 1" using p0 constant_poly by (simp add: one_pCons)
  have eval_one: "biv_univariate_eval (1::complex poly) (biv_monom 1 s rho) = 1"
    by (simp add: biv_univariate_eval_def one_pCons map_poly_pCons map_poly_0 poly_pCons)
  have monomial: "leading_form(int rho)( - int s)P = [:[:mu0 * c ^ k:]:] * (biv_monom 1 a b) ^ k"
    using newface by (simp only: p eval_one mult_1_right)
  have cardinality: "card(biv_support(leading_form(int rho)( - int s)P)) = 1"
   by (simp only: monomial; rule monomial_power_face_support_one[OF mu])
  have "1 < card(biv_support(leading_form(int rho)( - int s)P))"
   using crossing unfolding strict_crossing_def in_direction_def by blast
  then show False using cardinality by arith
 qed
 show ?thesis
   by (intro exI[of _ "mu0 * c ^ k"] exI[of _ k] exI[of _ a] exI[of _ b] exI[of _ p] exI[of _ f])
  (use mu k base p0 positive newface scalar in blast)
qed

end
