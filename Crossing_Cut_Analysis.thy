theory Crossing_Cut_Analysis
  imports Crossing_Base_Exclusions Negative_Face_Adjacency Scalar_Companion_Classification
    Weyl_Symbol_Contractions Crossing_Mate_Terminals Poisson_Bracket_Structure
    Ramified_Cut_Top_Face Sparse_Polynomial_Rigidity Diagonal_Binomial_Dispatch
begin

text \<open>Crossing cut formulas, multiplicities, root counts, cut endpoints, mass-six
crossing bounds, term counts, and pure-power face exclusion.\<close>

section \<open>Crossing Cut Formula\<close>

lemma crossing_cut_specialize_add:
 "map_poly (\<lambda>q. poly q 1) (F+G)=map_poly (\<lambda>q. poly q 1) F+map_poly (\<lambda>q. poly q 1) G"
 for F G::"complex bivariate"
 using cut_specialize_hom unfolding coefficient_hom_def by auto

lemma crossing_cut_specialize_mult:
 "map_poly (\<lambda>q. poly q 1) (F*G)=map_poly (\<lambda>q. poly q 1) F*map_poly (\<lambda>q. poly q 1) G"
 for F G::"complex bivariate"
 using cut_specialize_hom unfolding coefficient_hom_def by auto

lemma crossing_cut_specialize_monom:
 "map_poly (\<lambda>q. poly q 1) (biv_monom c a b)=[:c:]*[:0,1:]^b"
 for c::complex
 proof -
 have "map_poly (\<lambda>q. poly q 1) (biv_monom c a b)=
   map_poly (\<lambda>q. poly q 1) (monom (monom c a) b)"
   by (simp only: biv_monom_def)
 also have "...=monom c b"
   by (subst map_poly_monom)
     (simp_all only: poly_0 poly_monom power_one mult_1_right)
 also have "...=[:c:]*[:0,1:]^b" by (simp add: monom_altdef)
 finally show ?thesis .
qed

lemma crossing_substitution_eval:
 fixes p::"complex poly" and s rho::nat
 shows "map_poly (\<lambda>q. poly q 1) (biv_univariate_eval p (biv_monom 1 s rho))=pcompose p ([:0,1:]^rho)"
proof (induction p)
 case 0 then show ?case by simp
next
 case (pCons c p)
 show ?case
  by (simp only: biv_univariate_eval_pCons crossing_cut_specialize_add
   crossing_cut_specialize_mult crossing_cut_specialize_monom pCons.IH
   pcompose_pCons power_0 mult_1_right pCons_one mult_1_left)
qed

lemma crossingFace_general_cutPoly:
 fixes T::"complex poly_operator" and mu::complex and p::"complex poly"
 assumes face:
   "leading_form(int rho)(-int s) T=[:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval p (biv_monom 1 s rho))^k"
 shows "cut_poly(int rho)(-int s) T=[:mu:]*[:0,1:]^(b*k)*pcompose (p^k) ([:0,1:]^rho)"
proof -
 have scalar: "map_poly (\<lambda>q::complex poly. poly q 1) [:[:mu:]:]=[:mu:]"
   using crossing_cut_specialize_monom[of mu 0 0]
   by (simp only: biv_monom_def monom_0 power_0 mult_1_right)
 have compose_power: "pcompose(p^k) W=(pcompose p W)^k" for W::"complex poly"
   by (induction k) (simp_all add: pcompose_mult pcompose_1)
 show ?thesis
  by (simp only: cut_poly_def face crossing_cut_specialize_mult
   coefficient_hom_power[OF cut_specialize_hom] scalar
   crossing_cut_specialize_monom crossing_substitution_eval pCons_one mult_1_left
   power_mult_distrib power_mult compose_power mult.assoc)
qed

lemma homogeneous_specialization_natDegree_eq_degreeOf_Y:
 fixes F::"complex bivariate"
 assumes rho: "0<rho" and homogeneous: "weighted_homogeneous rho sigma m F"
 shows "degree(map_poly (\<lambda>q. poly q 1) F)=degree F"
proof (cases "F=0")
 case True then show ?thesis by simp
next
 case False
 have row: "coeff F(degree F)\<noteq>0" by (rule leading_coeff_neq_0[OF False])
 obtain i where coefficient: "coeff(coeff F(degree F))i\<noteq>0" using row by (auto simp: poly_eq_iff)
 have member: "(i,degree F)\<in>biv_support F" using coefficient
   by (simp add: biv_support_def biv_coeff_def)
 have weight: "pair_weight rho sigma(i,degree F)=m"
   using homogeneous member unfolding weighted_homogeneous_def by blast
 have leading: "coeff(map_poly (\<lambda>q. poly q 1) F)(degree F)\<noteq>0"
  using homogeneous_specialization_coeff_at_support[OF rho homogeneous weight] coefficient
    by (simp add: biv_coeff_def)
 have lower: "degree F\<le>degree(map_poly (\<lambda>q. poly q 1) F)" by (rule le_degree[OF leading])
 have upper: "degree(map_poly (\<lambda>q. poly q 1) F)\<le>degree F"
 proof (rule degree_le, intro allI impI)
  fix n assume "degree F<n"
  then have "coeff F n=0" by (rule coeff_eq_0)
  then show "coeff(map_poly (\<lambda>q. poly q 1) F)n=0" by (simp add: coeff_map_poly)
 qed
 show ?thesis using lower upper by arith
qed

section \<open>Crossing Cut Multiplicity\<close>

lemma crossingFace_general_cutPoly_nonzero_rootMultiplicity:
 fixes T::"complex poly_operator" and mu c::complex and r::"complex poly"
 assumes mu: "mu\<noteq>0" and rho: "0<rho" and r0: "coeff r 0=1" and c: "c\<noteq>0"
 and face: "leading_form (int rho) (-int s) T=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 shows "rootMultiplicity c (cut_poly (int rho) (-int s) T)=k*rootMultiplicity (c^rho) r"
proof -
 let ?g="[:mu:]*[:0,1:]^(b*k)"
 let ?e="pcompose r ([:0,1:]^rho)"
 have r: "r\<noteq>0" using r0 by auto
 have ev: "poly ?g c\<noteq>0" using mu c by simp
 have g: "?g\<noteq>0" using ev by auto
 have positive: "0<degree ([:0,1:]^rho::complex poly)" using rho by (simp add: degree_power_eq)
 have e: "?e\<noteq>0" using r by (simp only: pcompose_eq_0_iff[OF positive] not_False_eq_True)
 have product: "?g*?e^k\<noteq>0" using g e by simp
 have order_zero: "Polynomial.order c ?g=0" by (rule iffD2[OF Polynomial.order_eq_0_iff[OF g] ev])
 have gzero: "rootMultiplicity c ?g=0" by (simp only: rootMultiplicity_eq_order[OF g] order_zero)
 have shape: "cut_poly (int rho) (-int s) T=?g*?e^k"
   by (simp only: crossingFace_general_cutPoly[OF face] native_expand_power)
 show ?thesis by (simp only: shape native_rootMultiplicity_mult[OF product]
   native_rootMultiplicity_power rootMultiplicity_expand_at_nonzero[OF rho c r] gzero add_0_left)
qed

lemma crossingFace_general_cutPoly_zero_rootMultiplicity:
 fixes T::"complex poly_operator" and mu::complex and r::"complex poly"
 assumes mu: "mu\<noteq>0" and rho: "0<rho" and r0: "coeff r 0=1"
 and face: "leading_form (int rho) (-int s) T=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 shows "rootMultiplicity 0 (cut_poly (int rho) (-int s) T)=b*k"
proof -
 let ?g="[:mu:]*pcompose (r^k) ([:0,1:]^rho)"
 have rzero: "poly r 0=1" using r0 by (simp only: poly_0_coeff_0)
 have zero_power: "(0::complex)^rho=0" by (rule zero_power[OF rho])
 have eval: "poly ?g 0\<noteq>0" using mu rzero by (simp add: poly_pcompose zero_power)
 have g: "?g\<noteq>0" using eval by auto
 have product: "?g*[:0,1:]^(b*k)\<noteq>0" using g by simp
 have order_zero: "Polynomial.order 0 ?g=0" by (rule iffD2[OF Polynomial.order_eq_0_iff[OF g] eval])
 have gzero: "rootMultiplicity 0 ?g=0" by (simp only: rootMultiplicity_eq_order[OF g] order_zero)
 have shape: "cut_poly (int rho) (-int s) T=?g*[:0,1:]^(b*k)"
   by (simp only: crossingFace_general_cutPoly[OF face] mult_ac)
 have mono_nonzero: "([:0,1:]^(b*k)::complex poly)\<noteq>0" by simp
 have mono_order: "Polynomial.order (0::complex) ([:0,1:]^(b*k))=b*k"
   using Polynomial.order_power_n_n[where a="0::complex" and n="b*k"] by (simp only: minus_zero)
 have mono: "rootMultiplicity (0::complex) ([:0,1:]^(b*k))=b*k"
   by (simp only: rootMultiplicity_eq_order[OF mono_nonzero] mono_order)
 show ?thesis by (simp only: shape native_rootMultiplicity_mult[OF product] gzero mono add_0_left)
qed

lemma crossingFace_general_cutPoly_maxRootMult_of_full_scalar_root:
 fixes T::"complex poly_operator" and mu alpha::complex and p::"complex poly"
 assumes mu: "mu\<noteq>0" and rho: "0<rho" and k: "0<k" and p0: "coeff p 0=1"
 and alpha: "alpha\<noteq>0" and multiplicity: "rootMultiplicity alpha p=degree p"
 and degree: "0<degree p" and base: "b\<le>degree p"
 and face: "leading_form (int rho) (-int s) T=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval p (biv_monom 1 s rho))^k"
 shows "max_root_mult (cut_poly (int rho) (-int s) T)=k*degree p"
proof -
 let ?S="cut_poly (int rho) (-int s) T"
 have pnz: "p\<noteq>0" using degree by auto
 have positive: "0<degree ([:0,1:]^rho::complex poly)" using rho by (simp add: degree_power_eq)
 have en: "pcompose (p^k) ([:0,1:]^rho)\<noteq>0"
   using pnz by (simp only: pcompose_eq_0_iff[OF positive]; simp)
 have Snz: "?S\<noteq>0" using mu en by (simp only: crossingFace_general_cutPoly[OF face]; simp)
 have upper: "rootMultiplicity z ?S\<le>k*degree p" for z
 proof (cases "z=0")
   case True
   show ?thesis using mult_le_mono2[OF base, of k]
     by (simp only: True crossingFace_general_cutPoly_zero_rootMultiplicity[OF mu rho p0 face]
         mult.commute)
 next
   case False
   have bound: "rootMultiplicity (z^rho) p\<le>degree p"
     by (simp only: rootMultiplicity_eq_order[OF pnz]; rule Polynomial.order_degree[OF pnz])
   show ?thesis
     by (simp only: crossingFace_general_cutPoly_nonzero_rootMultiplicity[OF mu rho p0 False face];
         rule mult_le_mono2[OF bound])
 qed
 have maximum_upper: "max_root_mult ?S\<le>k*degree p"
   unfolding max_root_mult_def rootMultiplicity_eq_count_proots[symmetric]
   by (rule Max.boundedI) (use upper in auto)
 let ?B="[:0,1:]^rho-[:alpha:]"
 have Bdegree: "degree (?B::complex poly)=rho"
   using degree_add_eq_left[where p="[:0,1:]^rho::complex poly" and q="-[:alpha:]"] rho
   by (simp add: degree_power_eq diff_conv_add_uminus)
 have Bpositive: "0<degree ?B" using rho by (simp only: Bdegree)
 obtain z where root: "poly ?B z=0"
   using native_complex_polynomial_max_root_exists[where p="?B", OF Bpositive] by blast
 have power: "z^rho=alpha" using root by simp
 have z: "z\<noteq>0" using power alpha rho by auto
 have value_at_z: "rootMultiplicity z ?S=k*degree p"
   by (simp only: crossingFace_general_cutPoly_nonzero_rootMultiplicity[OF mu rho p0 z face] power
       multiplicity)
 have order_positive: "0<Polynomial.order z ?S" using value_at_z k degree
   by (simp only: rootMultiplicity_eq_order[OF Snz]; simp)
 have rootS: "poly ?S z=0" using order_positive by (simp add: Polynomial.order_root)
 have membership: "z\<in>set_mset(proots ?S)" using rootS Snz by simp
 let ?W="insert 0 ((\<lambda>z. count(proots ?S) z)`set_mset(proots ?S))"
 have finiteW: "finite ?W" by simp
 have count_member: "count(proots ?S)z\<in>?W"
   by (rule insertI2, rule imageI[OF membership])
 have count_bound: "count(proots ?S)z\<le>Max ?W" by (rule Max_ge[OF finiteW count_member])
 have count_value: "count(proots ?S)z=k*degree p"
   using value_at_z by (simp only: rootMultiplicity_eq_count_proots)
 have maximum_lower: "k*degree p\<le>max_root_mult ?S"
   using count_bound by (simp only: count_value max_root_mult_def)
 show ?thesis using maximum_upper maximum_lower by arith
qed

section \<open>Crossing Cut Root Count\<close>

lemma crossing_companion_specialization_degree:
 fixes f::"complex poly" and rho::nat
 assumes rho: "0<rho" and constant_term: "poly f 0\<noteq>0"
 shows "degree ([:0,1:]*pcompose f ([:0,1:]^rho))=1+rho*degree f"
proof -
 have eval: "poly(pcompose f ([:0,1:]^rho))0\<noteq>0"
   using constant_term by (simp add: poly_pcompose zero_power[OF rho])
 have nz: "pcompose f ([:0,1:]^rho)\<noteq>0" using eval by auto
 have Xnz: "([:0,1:]::complex poly)\<noteq>0" by simp
 have Xdegree: "degree([:0,1:]::complex poly)=1" by simp
 have power_degree: "degree([:0,1:]^rho::complex poly)=rho" by (simp add: degree_power_eq)
 show ?thesis
   by (simp only: degree_mult_eq[OF Xnz nz] Xdegree degree_pcompose power_degree mult.commute)
qed

lemma crossing_homogeneous_companion_specialization_degree:
 fixes F::"complex bivariate" and f::"complex poly" and rho s::nat
 assumes rho: "0<rho" and constant_term: "poly f 0\<noteq>0"
 and shape: "F=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 s rho)"
 shows "degree(map_poly (\<lambda>q. poly q 1) F)=1+rho*degree f"
proof -
 have mult: "map_poly (\<lambda>q. poly q 1)(A*B)=map_poly (\<lambda>q. poly q 1) A*map_poly (\<lambda>q. poly q 1) B"
   for A B::"complex bivariate"
   using cut_specialize_hom unfolding coefficient_hom_def by blast
 have map: "map_poly (\<lambda>q. poly q 1) F=[:0,1:]*pcompose f ([:0,1:]^rho)"
   by (simp only: shape crossing_cut_specialize_mult crossing_cut_specialize_monom
     crossing_substitution_eval power_one power_one_right pCons_one mult_1_left)
 show ?thesis by (simp only: map crossing_companion_specialization_degree[OF rho constant_term])
qed

lemma crossing_homogeneous_companion_degreeOf_Y:
 fixes F::"complex bivariate" and f::"complex poly" and rho s::nat
 assumes rho: "0<rho" and constant_term: "poly f 0\<noteq>0"
 and homogeneous: "weighted_homogeneous (int rho) (-int s) (int rho-int s) F"
 and shape: "F=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 s rho)"
 shows "degree F=1+rho*degree f"
proof -
 have rpos: "0<(int rho)" using rho by simp
 show ?thesis using homogeneous_specialization_natDegree_eq_degreeOf_Y[OF rpos homogeneous]
   crossing_homogeneous_companion_specialization_degree[OF rho constant_term shape] by simp
qed

lemma crossing_power_face_cutPoly:
 fixes P::"complex poly_operator" and mu::complex and r::"complex poly"
 assumes face: "leading_form (int rho) (-int s) P=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 shows "cut_poly (int rho) (-int s) P=[:mu:]*[:0,1:]^(b*k)*(pcompose r ([:0,1:]^rho))^k"
 by (simp only: crossingFace_general_cutPoly[OF face] native_expand_power)

lemma crossing_power_face_cutPoly_root_count:
 fixes P::"complex poly_operator" and mu::complex and r f::"complex poly"
 assumes direction: "s<rho" and base: "b<a" and r0: "coeff r 0=1"
 and cut: "cut_poly (int rho) (-int s) P\<noteq>0"
 and face: "leading_form (int rho) (-int s) P=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 shows "card(set_mset(proots(cut_poly (int rho) (-int s) P)))\<le>1+rho*degree f"
proof -
 have gen: "GenComp (rho-s)(a-b)(rho*a-s*b) r f"
   by (rule crossing_scalar_to_GenComp[OF direction base scalar])
 have rzero: "poly r 0=1" using r0 by (simp only: poly_0_coeff_0)
 have fnz: "f\<noteq>0" using GenComp_constant_relation[OF gen rzero] by auto
 have delta: "0<rho-s" using direction by arith
 have rho: "0<rho" using direction by arith
 show ?thesis
   by (rule GenComp_powered_face_root_count[OF gen delta rzero fnz rho cut crossing_power_face_cutPoly[OF face]])
qed

lemma crossing_power_face_cutPoly_roots_le_companion_degree:
 fixes P::"complex poly_operator" and F::"complex bivariate" and mu::complex and r f::"complex poly"
 assumes direction: "s<rho" and base: "b<a" and r0: "coeff r 0=1"
 and cut: "cut_poly (int rho) (-int s) P\<noteq>0"
 and face: "leading_form (int rho) (-int s) P=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 and shape: "F=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 s rho)"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 shows "card(set_mset(proots(cut_poly (int rho) (-int s) P)))\<le>degree(map_poly (\<lambda>q. poly q 1) F)"
proof -
 have gen: "GenComp (rho-s)(a-b)(rho*a-s*b) r f"
   by (rule crossing_scalar_to_GenComp[OF direction base scalar])
 have rzero: "poly r 0=1" using r0 by (simp only: poly_0_coeff_0)
 have fzero: "poly f 0\<noteq>0" using GenComp_constant_relation[OF gen rzero] by auto
 have rho: "0<rho" using direction by arith
 have degree: "degree(map_poly (\<lambda>q. poly q 1) F)=1+rho*degree f"
   by (rule crossing_homogeneous_companion_specialization_degree[OF rho fzero shape])
 show ?thesis
   by (simp only: degree;
       rule crossing_power_face_cutPoly_root_count[OF direction base r0 cut face scalar])
qed

lemma crossing_power_face_cutPoly_roots_le_companion_endpoint_Y:
 fixes P::"complex poly_operator" and F::"complex bivariate" and mu::complex and r f::"complex poly"
 assumes direction: "s<rho" and base: "b<a" and r0: "coeff r 0=1"
 and cut: "cut_poly (int rho) (-int s) P\<noteq>0"
 and face: "leading_form (int rho) (-int s) P=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 and homogeneous: "weighted_homogeneous (int rho) (-int s) (int rho-int s) F"
 and shape: "F=biv_monom 1 1 1*biv_univariate_eval f (biv_monom 1 s rho)"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 shows "card(set_mset(proots(cut_poly (int rho) (-int s) P)))\<le>degree F"
proof -
 have gen: "GenComp (rho-s)(a-b)(rho*a-s*b) r f"
   by (rule crossing_scalar_to_GenComp[OF direction base scalar])
 have rzero: "poly r 0=1" using r0 by (simp only: poly_0_coeff_0)
 have fzero: "poly f 0\<noteq>0" using GenComp_constant_relation[OF gen rzero] by auto
 have rho: "0<rho" using direction by arith
 have degree: "degree F=1+rho*degree f"
   by (rule crossing_homogeneous_companion_degreeOf_Y[OF rho fzero homogeneous shape])
 show ?thesis
   by (simp only: degree;
       rule crossing_power_face_cutPoly_root_count[OF direction base r0 cut face scalar])
qed

section \<open>Crossing Face Cut Root\<close>

lemma crossing_scalar_binomial_eval:
 "biv_univariate_eval ([:1,alpha:]^q) (biv_monom 1 s rho)=(1+biv_monom alpha s rho)^q"
proof -
 have linear: "biv_univariate_eval [:1,alpha:] (biv_monom 1 s rho)=1+biv_monom alpha s rho"
   by (simp add: biv_univariate_eval_def biv_monom_def map_poly_pCons one_pCons monom_0 mult_monom
       smult_monom)
 show ?thesis by (simp only: coefficient_hom_power[OF biv_univariate_eval_hom] linear)
qed

lemma crossingFace_cutPoly_maxRootMult:
 fixes T::"complex poly_operator" and q rho s e::nat
 assumes alpha: "alpha\<noteq>0" and nu: "nu\<noteq>0" and q: "0<q" and rho: "0<rho" and e: "0<e"
 and face: "leading_form (int rho) (-int s) T=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^e"
 shows "max_root_mult(cut_poly (int rho) (-int s) T)=q*e"
proof -
 let ?r="[:1,alpha:]^q"
 let ?beta="-inverse alpha"
 have beta: "?beta\<noteq>0" using alpha by simp
 have linear: "[:1,alpha:]=smult alpha [:-?beta,1:]"
   using alpha by (simp add: smult_pCons)
 have lnz: "([:1,alpha:]::complex poly)\<noteq>0" by simp
 have rnz: "?r\<noteq>0" using lnz by simp
 have degree: "degree([:1,alpha:]::complex poly)=1" using alpha by simp
 have rdegree: "degree ?r=q" by (simp only: degree_power_eq[OF lnz] degree mult_1_right)
 have root: "rootMultiplicity ?beta ?r=q"
 proof -
   have power: "?r=smult(alpha^q)([:-?beta,1:]^q)"
     by (simp only: linear smult_power)
   have scalar: "alpha^q\<noteq>0" using alpha by simp
   have poly_order: "Polynomial.order ?beta ?r=q"
     by (simp only: power Polynomial.order_smult[OF scalar] Polynomial.order_power_n_n)
   show ?thesis by (simp only: rootMultiplicity_eq_order[OF rnz] poly_order)
 qed
 have r0: "coeff ?r 0=1" by (simp add: coeff_0_power)
 have shape: "leading_form (int rho) (-int s) T=
   [:[:nu:]:]*(biv_monom 1 1 0*biv_univariate_eval ?r (biv_monom 1 s rho))^e"
   by (simp only: face crossing_primitive_base_binomial_form crossing_scalar_binomial_eval)
 have result: "max_root_mult(cut_poly (int rho) (-int s) T)=e*degree ?r"
   by (rule crossingFace_general_cutPoly_maxRootMult_of_full_scalar_root[where a=1 and b=0, OF nu rho e r0 beta])
     (use root rdegree q shape in auto)
 show ?thesis using result by (simp only: rdegree mult.commute)
qed

section \<open>Crossing Cut Consumer\<close>

lemma crossingPair_ending_grades_negative:
 fixes P Q::"complex poly_operator" and p q j rho s::nat
 assumes alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0" and nu: "nu\<noteq>0"
 and p: "0<p" and q: "2\<le>q" and j: "0<j" and s: "0<s"
 and parameter: "(q-1)*rho=q*s+1"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 and Qf: "leading_form (int rho) (-int s) Q=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
 shows "(\<exists>u\<in>biv_support(leading_form (int rho) (-int s) P). pair_grade u<0) \<and>
 (\<exists>u\<in>biv_support(leading_form (int rho) (-int s) Q). pair_grade u<0)"
proof -
 have rho: "0<rho" by (rule purePower_rho_pos[OF q parameter])
 have P: "(p+s*(q*p),rho*q*p)\<in>biv_support(leading_form (int rho) (-int s) P)"
   "pair_grade(p+s*(q*p),rho*q*p)=-(int p*int rho)"
   using crossingFace_ending_endpoint[OF alpha mu q s p parameter Pf] by blast+
 have Q: "(j+s*(q*j),rho*q*j)\<in>biv_support(leading_form (int rho) (-int s) Q)"
   "pair_grade(j+s*(q*j),rho*q*j)=-(int j*int rho)"
   using crossingFace_ending_endpoint[OF alpha nu q s j parameter Qf] by blast+
 have Ppositive: "0<int p*int rho" by (rule mult_pos_pos) (use p rho in simp_all)
 have Qpositive: "0<int j*int rho" by (rule mult_pos_pos) (use j rho in simp_all)
 have Pnegative: "pair_grade(p+s*(q*p),rho*q*p)<0" using P(2) Ppositive by arith
 have Qnegative: "pair_grade(j+s*(q*j),rho*q*j)<0" using Q(2) Qpositive by arith
 have Pexists: "\<exists>u\<in>biv_support(leading_form (int rho) (-int s) P). pair_grade u<0"
   by (rule bexI[where x="(p+s*(q*p),rho*q*p)"], rule Pnegative, rule P(1))
 have Qexists: "\<exists>u\<in>biv_support(leading_form (int rho) (-int s) Q). pair_grade u<0"
   by (rule bexI[where x="(j+s*(q*j),rho*q*j)"], rule Qnegative, rule Q(1))
 show ?thesis by (rule conjI[OF Pexists Qexists])
qed

lemma crossingPair_cutCorner_contradiction:
 fixes P Q::"complex poly_operator" and p q j rho s::nat
 assumes H: "GGVInputs" and alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0" and nu: "nu\<noteq>0"
 and p: "prime p" and q: "2\<le>q" and j: "1<j" and s: "0<s"
 and parameter: "(q-1)*rho=q*s+1" and cop: "coprime j p"
 and Pw: "v_degree (int rho) (-int s) P=int p*int rho"
 and Qw: "v_degree (int rho) (-int s) Q=int(rho*j)"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 and Qf: "leading_form (int rho) (-int s) Q=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
 and pair: "is_counterexample_pair P Q"
 shows False
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pair by (simp_all add: is_counterexample_pair_def)
 have rho: "0<rho" by (rule purePower_rho_pos[OF q parameter])
 have sr: "s<rho" by (rule purePower_s_lt_rho[OF q parameter])
 have dir: "is_direction (int rho) (-int s)" by (rule purePower_isDirection[OF q parameter])
 have p2: "2\<le>p" by (rule prime_ge_2_nat[OF p])
 have pp: "0<p" using p2 by arith
 have jp: "0<j" using j by arith
 have qp: "0<q" using q by arith
 have Ppos: "0<v_degree (int rho) (-int s) P" using pp rho by (simp only: Pw; simp)
 have Qpos: "0<v_degree (int rho) (-int s) Q" using jp rho by (simp only: Qw; simp)
 have Pge: "2*int rho\<le>int p*int rho" by (rule mult_right_mono) (use p2 in simp_all)
 have Qge: "2*int rho\<le>int j*int rho" by (rule mult_right_mono) (use j in simp_all)
 have small: "int rho+(-int s)<v_degree (int rho) (-int s) P+v_degree (int rho) (-int s) Q"
   using Pge Qge rho by (simp only: Pw Qw of_nat_mult; simp only: mult.commute; arith)
 have ratio: "\<not>v_degree (int rho) (-int s) P dvd v_degree (int rho) (-int s) Q"
   "\<not>v_degree (int rho) (-int s) Q dvd v_degree (int rho) (-int s) P"
   "v_degree (int rho) (-int s) Q*int p=v_degree (int rho) (-int s) P*int j"
   using primeMate_terminal_signed_ratio[OF P Q p j rho cop Pw Qw] by blast+
 have common: "in_direction (int rho) (-int s) P" "in_direction (int rho) (-int s) Q"
   using crossingPair_commonDirection[OF alpha mu nu pp qp jp s Pf Qf] by blast+
 have negatives: "\<exists>u\<in>biv_support(leading_form (int rho) (-int s) P). pair_grade u<0"
   "\<exists>u\<in>biv_support(leading_form (int rho) (-int s) Q). pair_grade u<0"
   using crossingPair_ending_grades_negative[OF alpha mu nu pp q jp s parameter Pf Qf] by blast+
 have start: "(p,0)\<in>biv_support(leading_form (int rho) (-int s) P)"
   "\<forall>u\<in>biv_support(leading_form (int rho) (-int s) P). pair_grade u\<le>pair_grade(p,0)"
   using crossingFace_starting_point[OF P mu s sr pp Pf] by blast+
 have root: "max_root_mult(cut_poly (int rho) (-int s) P)=q*p"
   by (rule crossingFace_cutPoly_maxRootMult[OF alpha mu qp rho pp Pf])
 have corner: "GGVCutCornerInput" by (rule GGVInputs_cutCorner[OF H])
 note chosen = corner[unfolded GGVCutCornerInput_def,
   THEN spec[where x=P], THEN spec[where x=Q],
   THEN spec[where x="int rho"], THEN spec[where x="-int s"],
   THEN spec[where x=p], THEN spec[where x="0::nat"],
   THEN spec[where x=j], THEN spec[where x=p], THEN spec[where x=q]]
 have rho_positive: "0<int rho" using rho by simp
 have sigma_nonpositive: "-int s\<le>0" by simp
 have p_gt_one: "1<p" using p2 by arith
 note applied = chosen[THEN mp, OF pair, THEN mp, OF dir,
   THEN mp, OF rho_positive, THEN mp, OF sigma_nonpositive,
   THEN mp, OF common(1), THEN mp, OF common(2),
   THEN mp, OF Ppos, THEN mp, OF Qpos, THEN mp, OF small,
   THEN mp, OF ratio(1), THEN mp, OF ratio(2),
   THEN mp, OF negatives(1), THEN mp, OF negatives(2),
   THEN mp, OF start(1), THEN mp, OF start(2), THEN mp, OF ratio(3),
   THEN mp, OF j, THEN mp, OF p_gt_one, THEN mp, OF cop, THEN mp, OF q]
 have forbidden: "\<not>(((of_nat p+((0::rat)- of_nat(max_root_mult(cut_poly (int rho) (-int s) P)))* of_int(-int s)/ of_int(int rho))/ of_nat p=
 of_nat q-1/ of_int(int rho)) \<and> (of_nat(max_root_mult(cut_poly (int rho) (-int s) P))::rat)/ of_nat p= of_nat q)"
   using applied by (simp only: of_nat_0 not_False_eq_True)
 have pnz: "(of_nat p::rat)\<noteq>0" using pp by simp
 have rnz: "(of_nat rho::rat)\<noteq>0" using rho by simp
 have normalized: "(1::rat)+ of_nat q* of_nat s/ of_nat rho= of_nat q-1/ of_nat rho"
   by (rule purePower_normalized_corner[OF q parameter])
 have first:
   "((of_nat p+((0::rat)- of_nat(q*p))* of_int(-int s)/ of_int(int rho))/ of_nat p)= of_nat q-1/ of_int(int rho)"
 proof -
   have numerator: "(of_nat p::rat)+(of_nat q* of_nat p)* of_nat s/ of_nat rho=
     of_nat p*(1+ of_nat q* of_nat s/ of_nat rho)"
     by (simp only: divide_inverse distrib_left mult_1_right mult_1_left mult.assoc
         mult.left_commute mult.commute)
   have cancellation: "(of_nat p*(1+ of_nat q* of_nat s/ of_nat rho)::rat)/ of_nat p=
     1+ of_nat q* of_nat s/ of_nat rho"
     by (simp only: times_divide_eq_left[symmetric] divide_self[OF pnz] mult_1_left)
   have reform:
     "((of_nat p+((0::rat)- of_nat(q*p))* of_int(-int s)/ of_int(int rho))/ of_nat p)=1+ of_nat q* of_nat s/ of_nat rho"
     by (simp only: of_nat_mult of_int_minus of_int_of_nat_eq diff_0 minus_mult_minus numerator
         cancellation)
   show ?thesis using trans[OF reform normalized] by (simp only: of_int_of_nat_eq)
 qed
 have second: "(of_nat(q*p)::rat)/ of_nat p= of_nat q" using pnz by (simp add: of_nat_mult)
 show False using forbidden first second by (simp only: root; blast)
qed

lemma crossingFace_strict_exclusion:
 fixes P Q::"complex poly_operator" and p q rho s::nat
 assumes H: "GGVInputs" and alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0" and p: "prime p"
 and q: "2\<le>q" and s: "0<s" and parameter: "(q-1)*rho=q*s+1"
 and Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
 and pair: "is_counterexample_pair P Q"
 shows False
proof -
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have rho: "0<rho" by (rule purePower_rho_pos[OF q parameter])
 have sr: "s<rho" by (rule purePower_s_lt_rho[OF q parameter])
 have dir: "is_direction (int rho) (-int s)" by (rule purePower_isDirection[OF q parameter])
 have pp: "0<p" using prime_ge_2_nat[OF p] by arith
 have start: "(p,0)\<in>biv_support(leading_form (int rho) (-int s) P)"
   by (rule crossing_power_starting_support[OF mu rho Pf])
 have Pw: "v_degree (int rho) (-int s) P=int p*int rho"
   using weight_of_mem_leadingForm[OF P start] by (simp add: pair_weight_def mult.commute)
 obtain Q' j nu where pair': "is_counterexample_pair P Q'" and j: "1<j" and cop: "coprime j p" and nu: "nu\<noteq>0"
 and Qw: "v_degree (int rho) (-int s) Q'=int(rho*j)"
 and Qf: "leading_form (int rho) (-int s) Q'=[:[:nu:]:]*(crossing_primitive_base alpha q rho s)^j"
   using crossingFace_prime_terminal[OF H mu p s sr dir Pw Pf pair] by blast
 show False
   by (rule crossingPair_cutCorner_contradiction[OF H alpha mu nu p q j s parameter cop Pw Qw Pf Qf pair'])
qed

section \<open>Crossing Cut Endpoint\<close>

lemma crossing_monomial_weight_bound:
 fixes s rho a b::nat
 assumes direction: "s<rho" and base: "b<a"
 shows "s*b\<le>rho*a"
proof -
 have one: "s*b\<le>s*a" by (rule mult_le_mono2) (use base in arith)
 have two: "s*a\<le>rho*a" by (rule mult_le_mono1) (use direction in arith)
 show ?thesis using one two by arith
qed

lemma crossing_parameter_delta_le_W:
 fixes s rho a b::nat
 assumes direction: "s<rho" and base: "b<a"
 shows "rho-s\<le>rho*a-s*b"
proof -
 have one: "rho*(b+1)\<le>rho*a" by (rule mult_le_mono2) (use base in arith)
 have two: "s*b\<le>rho*b" by (rule mult_le_mono1) (use direction in arith)
 show ?thesis using one two by (simp only: distrib_left mult_1_right; arith)
qed

lemma crossing_scalar_degree_cut_endpoint_identity:
 fixes rho s a b e L::nat
 assumes direction: "s<rho" and base: "b<a"
 and identity: "(rho-s)*e=(a-b)+(rho*a-s*b)*L"
 shows "(rho*a-s*b)*(1+rho*L)=(rho-s)*(b+rho*e)"
proof -
 have bound: "s*b\<le>rho*a" by (rule crossing_monomial_weight_bound[OF direction base])
 have dz: "(int rho-int s)*int e=(int a-int b)+(int rho*int a-int s*int b)*int L"
   using arg_cong[where f=int, OF identity] direction base bound
   by (simp add: of_nat_diff)
 have scaled: "int rho*((int rho-int s)*int e)=
   int rho*((int a-int b)+(int rho*int a-int s*int b)*int L)"
   by (rule arg_cong[OF dz])
 have calculation: "(int rho*int a-int s*int b)*(1+int rho*int L)-
   (int rho-int s)*(int b+int rho*int e)=
   int rho*((int a-int b)+(int rho*int a-int s*int b)*int L)-
   int rho*((int rho-int s)*int e)" by (simp add: algebra_simps)
 have equality: "(int rho*int a-int s*int b)*(1+int rho*int L)=
   (int rho-int s)*(int b+int rho*int e)" using scaled calculation by arith
 have cast_natural: "int((rho*a-s*b)*(1+rho*L))=int((rho-s)*(b+rho*e))"
   using equality
   by (simp only: of_nat_mult of_nat_add of_nat_diff[OF bound]
     of_nat_diff[OF less_imp_le[OF direction]] of_nat_1)
 show ?thesis by (rule of_nat_eq_iff[where 'a=int, THEN iffD1, OF cast_natural])
qed

lemma crossing_general_scalar_facts:
 fixes rho s a b::nat and r f::"complex poly"
 assumes direction: "s<rho" and base: "b<a" and r0: "coeff r 0=1" and r: "0<degree r"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 shows "0<degree f \<and> degree f<degree r \<and>
   (rho-s)*degree r=(a-b)+(rho*a-s*b)*degree f \<and>
   (\<forall>alpha. poly r alpha=0 \<longrightarrow> poly f alpha=0 \<and>
    alpha*poly(pderiv f)alpha*(of_nat(rho-s)* of_nat(rootMultiplicity alpha r)- of_nat(rho*a-s*b))=1)"
proof -
 have gen: "GenComp(rho-s)(a-b)(rho*a-s*b) r f"
   by (rule crossing_scalar_to_GenComp[OF direction base scalar])
 have delta: "0<rho-s" using direction by arith
 have H: "0<a-b" using base by arith
 have bound: "rho-s\<le>rho*a-s*b" by (rule crossing_parameter_delta_le_W[OF direction base])
 have zero: "poly r 0=1" using r0 by (simp only: poly_0_coeff_0)
 have f: "0<degree f" by (rule GenComp_natDegree_f_pos[OF gen delta zero r])
 show ?thesis using f GenComp_natDegree_f_lt[OF gen H bound r f]
   GenComp_degree_identity[OF gen r f] GenComp_root_slope[OF gen delta zero] by blast
qed

lemma crossingFace_general_cutPoly_natDegree:
 fixes T::"complex poly_operator" and mu::complex and r::"complex poly"
 assumes mu: "mu\<noteq>0" and rho: "0<rho" and r0: "coeff r 0=1"
 and face: "leading_form (int rho) (-int s) T=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 shows "degree(cut_poly (int rho) (-int s) T)=b*k+rho*k*degree r"
proof -
 have r: "r\<noteq>0" using r0 by auto
 have positive: "0<degree ([:0,1:]^rho::complex poly)" using rho by (simp add: degree_power_eq)
 have expanded: "pcompose r ([:0,1:]^rho)\<noteq>0"
   using r by (simp only: pcompose_eq_0_iff[OF positive] not_False_eq_True)
 show ?thesis using mu expanded
   by (simp add: crossing_power_face_cutPoly[OF face] degree_mult_eq degree_power_eq degree_pcompose
       mult_ac)
qed

lemma native_fixedPointEuler_constant:
 "fixedPointEuler rho sigma [:[:c:]:]=0"
 for c::complex
 by (simp add: fixedPointEuler_def biv_dx_def biv_dy_def map_poly_pCons pderiv_pCons)

lemma native_fixedPointEuler_power:
 "fixedPointEuler rho sigma (F^k)=[:[:of_nat k:]:]*F^(k-1)*fixedPointEuler rho sigma F"
 for F::"complex bivariate"
proof -
 have successor: "fixedPointEuler rho sigma (F^(Suc n))=
   of_nat(Suc n)*F^n*fixedPointEuler rho sigma F" for n
 proof (induction n)
  case 0 show ?case
    by (simp only: One_nat_def[symmetric] power_one_right power_0 of_nat_1 mult_1_left mult_1_right)
 next
  case (Suc n)
  have step: "fixedPointEuler rho sigma (F^(Suc(Suc n)))=
    fixedPointEuler rho sigma F*F^(Suc n)+F*fixedPointEuler rho sigma(F^(Suc n))"
    by (subst power_Suc; rule fixedPointEuler_mul)
  show ?case
    by (rule trans[OF step]; simp only: Suc.IH; simp only: power_Suc of_nat_Suc;
        simp only: algebra_simps mult_1_left)
 qed
 show ?thesis
 proof (cases k)
  case 0 show ?thesis by (simp add: 0 one_pCons native_fixedPointEuler_constant)
 next
  case (Suc n)
  show ?thesis by (simp only: Suc successor diff_Suc_1 of_nat_poly[symmetric])
 qed
qed

lemma crossing_general_scalar_substitution_homogeneous:
 "weighted_homogeneous (int rho) (-int s) 0 (biv_univariate_eval r (biv_monom 1 s rho))"
 for r::"complex poly"
proof -
 let ?E="biv_univariate_eval r (biv_monom 1 s rho)"
 have dx: "biv_monom 1 1 0*biv_dx ?E=
   [:[:of_nat s:]:]*biv_monom 1 s rho*biv_univariate_eval(pderiv r)(biv_monom 1 s rho)"
   using euler_crossing_x[where a=0 and b=0 and A=r and s=s and rho=rho]
   by (simp add: biv_monom_def monom_0; simp only: crossing_inner_unit smult_1_left)
 have dy: "biv_monom 1 0 1*biv_dy ?E=
   [:[:of_nat rho:]:]*biv_monom 1 s rho*biv_univariate_eval(pderiv r)(biv_monom 1 s rho)"
   using euler_crossing_y[where a=0 and b=0 and A=r and s=s and rho=rho]
   by (simp add: biv_monom_def monom_0; simp only: crossing_inner_unit smult_1_left)
 have negative_constant: "[:[:-(of_nat s::complex):]:]=-[:[:of_nat s:]:]"
   by (simp only: minus_pCons minus_zero)
 have constant_negative: "[:-(c::complex):]=-[:c:]" for c
   by (simp only: minus_pCons minus_zero)
 have eq: "fixedPointEuler (int rho) (-int s) ?E=0"
   by (simp only: fixedPointEuler_def dx dy joseph_smult_constant
     of_int_of_nat_eq of_int_minus negative_constant; simp add: algebra_simps;
     simp only: constant_negative smult_minus_left right_minus)
 show ?thesis
   by (rule homogeneous_of_fixedPointEuler) (simp only: eq of_int_0 pCons_0_0 smult_0_left)
qed

lemma crossingFace_general_weight:
 fixes P::"complex poly_operator" and mu::complex and r::"complex poly"
 assumes direction: "s<rho" and base: "b<a"
 and cut: "cut_poly (int rho) (-int s) P\<noteq>0"
 and face: "leading_form (int rho) (-int s) P=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 shows "v_degree (int rho) (-int s) P=int k*int(rho*a-s*b)"
proof -
 let ?W="int(rho*a-s*b)"
 let ?B="biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho)"
 have bound: "s*b\<le>rho*a" by (rule crossing_monomial_weight_bound[OF direction base])
 have monomial: "weighted_homogeneous (int rho) (-int s) ?W (biv_monom (1::complex) a b)"
   using bound
     by (auto simp: weighted_homogeneous_def weighted_support_monom pair_weight_def of_nat_diff)
 have monomial_euler:
   "fixedPointEuler (int rho) (-int s) (biv_monom (1::complex) a b)=smult [:of_int ?W:] (biv_monom 1 a b)"
   by (rule fixedPointEuler_of_homogeneous[OF monomial])
 have scalar_euler:
   "fixedPointEuler (int rho) (-int s) (biv_univariate_eval r(biv_monom 1 s rho))=0"
   using fixedPointEuler_of_homogeneous[OF crossing_general_scalar_substitution_homogeneous[of rho s r]]
     by simp
 have base_euler: "fixedPointEuler (int rho) (-int s) ?B=[:[:of_int ?W:]:]*?B"
   by (simp only: fixedPointEuler_mul monomial_euler scalar_euler joseph_smult_constant
       mult_zero_right add_0_right mult.assoc)
 have scalar_constant: "fixedPointEuler (int rho) (-int s) [:[:mu:]:]=0"
   by (rule native_fixedPointEuler_constant)
 have eq: "fixedPointEuler (int rho) (-int s) (leading_form (int rho) (-int s) P)=
   smult [:of_int(int k*?W):] (leading_form (int rho) (-int s) P)"
 proof -
  have product: "fixedPointEuler (int rho) (-int s) (leading_form (int rho) (-int s) P)=
    fixedPointEuler (int rho) (-int s) [:[:mu:]:]*?B^k+
    [:[:mu:]:]*fixedPointEuler (int rho) (-int s) (?B^k)"
    by (simp only: face; rule fixedPointEuler_mul)
  have derivative: "fixedPointEuler (int rho) (-int s) (leading_form (int rho) (-int s) P)=
    [:[:mu:]:]*([:[:of_nat k:]:]*?B^(k-1)*([:[:of_int ?W:]:]*?B))"
    by (simp only: product scalar_constant native_fixedPointEuler_power
      base_euler mult_zero_left add_0_left)
  have constant_mult: "[:[:(x::complex)*y:]:]=[:[:x:]:]*[:[:y:]:]" for x y
    by simp
  show ?thesis
    by (rule trans[OF derivative];
      simp only: face joseph_smult_constant of_int_mult of_int_of_nat_eq
      constant_mult of_nat_poly[symmetric] of_int_poly[symmetric]; cases k;
      simp only: of_nat_0 of_nat_Suc power_0 power_Suc diff_Suc_1
        pCons_0_0 mult_zero_left mult_zero_right;
      simp only: algebra_simps)
 qed
 have hom: "weighted_homogeneous (int rho) (-int s) (int k*?W) (leading_form (int rho) (-int s) P)"
   by (rule homogeneous_of_fixedPointEuler[OF eq])
 have lead:
   "weighted_homogeneous (int rho) (-int s) (v_degree (int rho) (-int s) P) (leading_form (int rho) (-int s) P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have nonzero: "leading_form (int rho) (-int s) P\<noteq>0" using cut by (auto simp: cut_poly_def)
 have nonempty: "biv_support(leading_form (int rho) (-int s) P)\<noteq>{}"
   using nonzero by (simp only: biv_support_empty_iff not_False_eq_True)
 obtain u::"nat\<times>nat" where u: "u\<in>biv_support(leading_form (int rho) (-int s) P)"
   using nonempty by blast
 have hweight: "pair_weight (int rho) (-int s) u=int k*?W"
   by (rule bspec[OF hom[unfolded weighted_homogeneous_def] u])
 have lweight: "pair_weight (int rho) (-int s) u=v_degree (int rho) (-int s) P"
   by (rule bspec[OF lead[unfolded weighted_homogeneous_def] u])
 show ?thesis by (rule trans[OF sym[OF lweight] hweight])
qed


lemma crossing_power_face_cutPoly_companion_degree_identity:
 fixes P::"complex poly_operator" and mu::complex and r f::"complex poly"
 assumes direction: "s<rho" and base: "b<a" and mu: "mu\<noteq>0"
 and r0: "coeff r 0=1" and r: "0<degree r"
 and face: "leading_form (int rho) (-int s) P=
   [:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r (biv_monom 1 s rho))^k"
 and cut: "cut_poly (int rho) (-int s) P\<noteq>0"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 shows "v_degree (int rho) (-int s) P*int(1+rho*degree f)=
   (int rho+ramified_cut_exponent rho (int rho) (-int s))*int(degree(cut_poly (int rho) (-int s) P))"
proof -
 have rho: "0<rho" using direction by arith
 have facts: "(rho-s)*degree r=(a-b)+(rho*a-s*b)*degree f"
   using crossing_general_scalar_facts[OF direction base r0 r scalar] by blast
 have numeric: "(rho*a-s*b)*(1+rho*degree f)=(rho-s)*(b+rho*degree r)"
   by (rule crossing_scalar_degree_cut_endpoint_identity[OF direction base facts])
 have degree: "degree(cut_poly (int rho) (-int s) P)=b*k+rho*k*degree r"
   by (rule crossingFace_general_cutPoly_natDegree[OF mu rho r0 face])
 have weight: "v_degree (int rho) (-int s) P=int k*int(rho*a-s*b)"
   by (rule crossingFace_general_weight[OF direction base cut face])
 have exponent: "ramified_cut_exponent rho (int rho) (-int s)=-int s"
   using rho by (simp add: ramified_cut_exponent_def)
 have cast: "int(rho*a-s*b)*int(1+rho*degree f)=(int rho-int s)*int(b+rho*degree r)"
   using arg_cong[where f=int, OF numeric]
   by (simp only: of_nat_mult of_nat_diff[OF less_imp_le[OF direction]])
 have scaled: "int k*(int(rho*a-s*b)*int(1+rho*degree f))=
   int k*((int rho-int s)*int(b+rho*degree r))" by (rule arg_cong[OF cast])
 have regroup: "int k*((int rho-int s)*int(b+rho*degree r))=
   (int rho-int s)*int(b*k+rho*k*degree r)"
   by (simp add: of_nat_add of_nat_mult algebra_simps)
 have final: "(int k*int(rho*a-s*b))*int(1+rho*degree f)=
   (int rho-int s)*int(b*k+rho*k*degree r)"
   using trans[OF scaled regroup] by (simp only: mult.assoc)
 show ?thesis using final by (simp only: weight degree exponent diff_conv_add_uminus)
qed

section \<open>Crossing Mass Six\<close>

lemma crossing_parameter_weight_identity:
 fixes rho s a b::nat
 assumes direction: "s<rho" and base: "b<a"
 shows "rho*a-s*b=(rho-s)*a+s*(a-b)"
proof -
 have bound: "s*b\<le>rho*a" by (rule crossing_monomial_weight_bound[OF direction base])
 have signed: "int(rho*a-s*b)=int((rho-s)*a+s*(a-b))"
  using direction base bound by (simp add: of_nat_diff algebra_simps)
 show ?thesis by (rule of_nat_eq_iff[where 'a=int, THEN iffD1, OF signed])
qed

lemma crossing_maxMultiplicity_gt_a:
 fixes rho s a b e L q::nat
 assumes s: "0<s" and direction: "s<rho" and base: "b<a" and L: "0<L"
 and identity: "(rho-s)*e=(a-b)+(rho*a-s*b)*L" and bound: "e\<le>q*L"
 shows "a<q"
proof -
 have H: "0<a-b" using base by arith
 have multiplied: "(rho-s)*e\<le>(rho-s)*(q*L)" by (rule mult_le_mono2[OF bound])
 have product: "(rho-s)*e\<le>((rho-s)*q)*L" using multiplied by (simp add: mult.assoc)
 have strict: "(rho*a-s*b)*L<((rho-s)*q)*L" using product identity H by arith
 have weights: "rho*a-s*b<(rho-s)*q" using strict L by (simp add: mult_less_cancel2)
 have shape: "rho*a-s*b=(rho-s)*a+s*(a-b)"
   by (rule crossing_parameter_weight_identity[OF direction base])
 show ?thesis
 proof (rule ccontr)
  assume "\<not>a<q"
  then have "q\<le>a" by arith
  then have product: "(rho-s)*q\<le>(rho-s)*a" by (rule mult_le_mono2)
  show False using weights product shape by arith
 qed
qed

lemma crossing_exists_rootMultiplicity_gt_a:
 fixes rho s a b::nat and r f::"complex poly"
 assumes s: "0<s" and direction: "s<rho" and base: "b<a" and r0: "coeff r 0=1" and r: "0<degree r"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 shows "\<exists>alpha. poly r alpha=0 \<and> a<rootMultiplicity alpha r \<and>
 (\<forall>beta. poly r beta=0 \<longrightarrow> rootMultiplicity beta r\<le>rootMultiplicity alpha r)"
proof -
 have facts: "0<degree f \<and> degree f<degree r \<and>
 (rho-s)*degree r=(a-b)+(rho*a-s*b)*degree f \<and>
 (\<forall>alpha. poly r alpha=0 \<longrightarrow> poly f alpha=0 \<and>
 alpha*poly(pderiv f)alpha*(of_nat(rho-s)* of_nat(rootMultiplicity alpha r)- of_nat(rho*a-s*b))=1)"
  by (rule crossing_general_scalar_facts[OF direction base r0 r scalar])
 obtain alpha where root: "poly r alpha=0" and maximal: "\<forall>beta. poly r beta=0 \<longrightarrow> rootMultiplicity beta r\<le>rootMultiplicity alpha r"
  using exists_max_rootMultiplicity[OF r] by blast
 have rnz: "r\<noteq>0" using r by auto
 have fnz: "f\<noteq>0" using facts by auto
 have roots: "\<And>beta. poly r beta=0 \<Longrightarrow> poly f beta=0" using facts by blast
 have multiplicity: "rootMultiplicity beta r\<le>rootMultiplicity alpha r" if "poly r beta=0" for beta
  by (rule mp[OF spec[where x=beta, OF maximal] that])
 have order: "degree r\<le>rootMultiplicity alpha r*degree f"
  by (rule degree_le_maxMultiplicity_mul_companionDegree[where q="rootMultiplicity alpha r", OF rnz fnz roots multiplicity])
 have L: "0<degree f" and identity: "(rho-s)*degree r=(a-b)+(rho*a-s*b)*degree f"
   using facts by blast+
 have large: "a<rootMultiplicity alpha r"
   by (rule crossing_maxMultiplicity_gt_a[OF s direction base L identity order])
 show ?thesis using root maximal large by blast
qed

lemma crossing_power_multiplicity_lt_termCount:
 fixes r::"complex poly"
 assumes r0: "coeff r 0=1" and root: "poly r alpha=0"
 shows "k*rootMultiplicity alpha r<termCount(r^k)"
proof -
 have r: "r\<noteq>0" using r0 by auto
 have alpha: "alpha\<noteq>0" using root r0 by (auto simp: poly_0_coeff_0)
 have divides: "([:0,1:]-[:alpha:])^(k*rootMultiplicity alpha r) dvd r^k"
 proof -
  have "([:-alpha,1:]^Polynomial.order alpha r)^k dvd r^k"
    by (rule dvd_power_same[OF Polynomial.order_1])
  then show ?thesis
    by (simp only: rootMultiplicity_eq_order[OF r] power_mult[symmetric] mult.commute; simp)
 qed
 show ?thesis by (rule pow_dvd_imp_lt_termCount[OF _ alpha divides]) (use r in simp)
qed

lemma crossing_six_parameter_arithmetic:
 fixes k a b q t::nat
 assumes k: "2\<le>k" and base: "b<a" and q: "a<q" and product: "k*q<t" and t: "t\<le>6"
 shows "k=2 \<and> a=1 \<and> b=0 \<and> q=2"
proof -
 have q2: "2\<le>q" using base q by arith
 have one: "2*q\<le>k*q" by (rule mult_le_mono1[OF k])
 have two: "k*2\<le>k*q" by (rule mult_le_mono2[OF q2])
 show ?thesis using one two product t k q2 base q by arith
qed

lemma crossing_mass_six_parameters_of_scalar:
 fixes rho s a b k::nat and r f::"complex poly"
 assumes s: "0<s" and direction: "s<rho" and base: "b<a" and k: "2\<le>k"
 and r0: "coeff r 0=1" and r: "0<degree r"
 and scalar: "[:of_nat rho- of_nat s:]*[:0,1:]*f*pderiv r-
 (([:of_nat a- of_nat b:]*f+[:of_nat rho* of_nat a- of_nat s* of_nat b:]*[:0,1:]*pderiv f+1)*r)=0"
 and terms: "termCount(r^k)\<le>6"
 shows "k=2 \<and> a=1 \<and> b=0 \<and> (\<exists>alpha. poly r alpha=0 \<and> rootMultiplicity alpha r=2)"
proof -
 obtain alpha where root: "poly r alpha=0" and large: "a<rootMultiplicity alpha r"
  using crossing_exists_rootMultiplicity_gt_a[OF s direction base r0 r scalar] by blast
 have product: "k*rootMultiplicity alpha r<termCount(r^k)"
   by (rule crossing_power_multiplicity_lt_termCount[OF r0 root])
 have parameters: "k=2 \<and> a=1 \<and> b=0 \<and> rootMultiplicity alpha r=2"
  by (rule crossing_six_parameter_arithmetic[OF k base large product terms])
 show ?thesis using parameters root by blast
qed

section \<open>Crossing Term Count\<close>

lemma crossing_pcompose_power:
 "pcompose (p^k) q=(pcompose p q)^k" for p q::"complex poly"
 by (induction k) (simp_all add: pcompose_mult pcompose_1)

lemma crossing_pcompose_monom:
 "pcompose (monom c n) ([:0,1:]^rho)=monom c (n*rho)" for c::complex
proof -
 have power: "(([:0,1:]::complex poly)^rho)^n=[:0,1:]^(n*rho)"
   by (simp only: power_mult[symmetric] mult.commute)
 show ?thesis
   by (simp add: monom_altdef pcompose_smult crossing_pcompose_power pcompose_pCons power)
qed

lemma crossing_expand_reconstruction:
 "pcompose r ([:0,1:]^rho)=(\<Sum>n\<le>degree r. monom (coeff r n)(n*rho))" for r::"complex poly"
proof -
 have "r=(\<Sum>n\<le>degree r. monom (coeff r n)n)" using poly_as_sum_of_monoms[of r] by simp
 then have evaluated:
   "pcompose r ([:0,1:]^rho)=pcompose (\<Sum>n\<le>degree r. monom (coeff r n)n) ([:0,1:]^rho)"
  by (rule arg_cong)
 show ?thesis by (simp only: evaluated pcompose_sum crossing_pcompose_monom)
qed

lemma crossing_expand_coeff:
 fixes r::"complex poly"
 assumes rho: "0<rho"
 shows "coeff(pcompose r ([:0,1:]^rho))(n*rho)=coeff r n"
proof -
 have indices: "k*rho=n*rho \<longleftrightarrow> n=k" for k using rho by auto
 have coefficient: "coeff(pcompose r ([:0,1:]^rho))(n*rho)=
 (\<Sum>k\<le>degree r. if n=k then coeff r k else 0)"
  by (simp only: crossing_expand_reconstruction coeff_sum coeff_monom indices)
 show ?thesis
 proof (cases "n\<le>degree r")
  case True then show ?thesis by (simp add: coefficient sum.delta')
 next
  case False
  have zero: "coeff r n=0" by (rule coeff_eq_0) (use False in arith)
  show ?thesis using False zero by (simp add: coefficient sum.delta')
 qed
qed

lemma support_expand_eq:
 fixes r::"complex poly"
 assumes rho: "0<rho"
 shows "sparse_support(pcompose r ([:0,1:]^rho))=(\<lambda>n. n*rho) ` sparse_support r"
proof (rule Set.set_eqI)
 fix n
 show "n\<in>sparse_support(pcompose r ([:0,1:]^rho)) \<longleftrightarrow> n\<in>(\<lambda>k. k*rho) ` sparse_support r"
 proof
  assume member: "n\<in>sparse_support(pcompose r ([:0,1:]^rho))"
  have coefficient: "coeff(pcompose r ([:0,1:]^rho)) n=
    (\<Sum>k\<le>degree r. if n=k*rho then coeff r k else 0)"
    by (simp only: crossing_expand_reconstruction coeff_sum coeff_monom eq_commute)
  have nonzero: "(\<Sum>k\<le>degree r. if n=k*rho then coeff r k else 0)\<noteq>0"
    using member by (simp add: sparse_support_def coefficient)
  have exists: "\<exists>k\<le>degree r. n=k*rho \<and> coeff r k\<noteq>0"
  proof (rule ccontr)
   assume "\<not>(\<exists>k\<le>degree r. n=k*rho \<and> coeff r k\<noteq>0)"
   then have zero: "\<And>k. k\<le>degree r \<Longrightarrow> (if n=k*rho then coeff r k else 0)=0" by auto
   have "(\<Sum>k\<le>degree r. if n=k*rho then coeff r k else 0)=0" by (rule sum.neutral) (use zero in auto)
   then show False using nonzero by contradiction
  qed
  then show "n\<in>(\<lambda>k. k*rho) ` sparse_support r" by auto
 next
  assume "n\<in>(\<lambda>k. k*rho) ` sparse_support r"
  then obtain k where k: "k\<in>sparse_support r" and n: "n=k*rho" by blast
  show "n\<in>sparse_support(pcompose r ([:0,1:]^rho))"
    using k by (simp add: n crossing_expand_coeff[OF rho])
 qed
qed

lemma termCount_expand_eq:
 assumes rho: "0<rho"
 shows "termCount(pcompose(r::complex poly)([:0,1:]^rho))=termCount r"
proof -
 have injective: "inj_on (\<lambda>n::nat. n*rho) (sparse_support r)" using rho by (auto simp: inj_on_def)
 show ?thesis by (simp only: termCount_def support_expand_eq[OF rho] card_image[OF injective])
qed

lemma support_X_pow_mul_eq:
 "sparse_support([:0,1:]^k*(r::complex poly))=(\<lambda>n. k+n) ` sparse_support r"
proof -
 have X: "[:0,1:]^k=monom (1::complex) k" by (simp add: monom_altdef)
 show ?thesis
 proof (rule Set.set_eqI)
   fix x
   show "x\<in>sparse_support([:0,1:]^k*r) \<longleftrightarrow> x\<in>(\<lambda>n. k+n) ` sparse_support r"
   proof
     assume member: "x\<in>sparse_support([:0,1:]^k*r)"
     have lower: "k\<le>x" and coefficient: "coeff r (x-k)\<noteq>0"
       using member
         by (auto simp: X sparse_support_def coeff_monom_mult mult_1_left split: if_splits)
     have eq: "x=k+(x-k)" using lower by arith
     show "x\<in>(\<lambda>n. k+n) ` sparse_support r"
       by (rule image_eqI[where x="x-k"]) (use eq coefficient in \<open>auto simp: sparse_support_def\<close>)
   next
     assume member: "x\<in>(\<lambda>n. k+n) ` sparse_support r"
     then obtain n where n: "n\<in>sparse_support r" and x: "x=k+n" by (rule imageE)
     show "x\<in>sparse_support([:0,1:]^k*r)"
       using n by (simp add: x X sparse_support_def coeff_monom_mult)
   qed
 qed
qed

lemma termCount_X_pow_mul_eq:
 "termCount([:0,1:]^k*(r::complex poly))=termCount r"
proof -
 have injective: "inj_on (\<lambda>n::nat. k+n) (sparse_support r)" by (simp add: inj_on_def)
 show ?thesis by (simp only: termCount_def support_X_pow_mul_eq card_image[OF injective])
qed

lemma support_C_mul_eq:
 assumes c: "c\<noteq>0"
 shows "sparse_support([:c:]*(r::complex poly))=sparse_support r"
 using c by (auto simp: sparse_support_def)

lemma termCount_C_mul_eq:
 assumes c: "c\<noteq>0"
 shows "termCount([:c:]*(r::complex poly))=termCount r"
 by (simp only: termCount_def support_C_mul_eq[OF c])

lemma crossingFace_general_termCount_eq:
 fixes T::"complex poly_operator" and mu::complex and r::"complex poly"
 assumes mu: "mu\<noteq>0" and rho: "0<rho"
 and face:
   "leading_form(int rho)(-int s)T=[:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r(biv_monom 1 s rho))^k"
 shows "termCount(cut_poly(int rho)(-int s)T)=termCount(r^k)"
 by (simp only: crossingFace_general_cutPoly[OF face] mult.assoc termCount_C_mul_eq[OF mu]
     termCount_X_pow_mul_eq termCount_expand_eq[OF rho])

lemma crossingFace_general_termCount_le_mass:
 fixes T::"complex poly_operator" and mu::complex and r::"complex poly"
 assumes T: "T\<in>weyl_algebra" and mu: "mu\<noteq>0" and direction: "s<rho"
 and face:
   "leading_form(int rho)(-int s)T=[:[:mu:]:]*(biv_monom 1 a b*biv_univariate_eval r(biv_monom 1 s rho))^k"
 shows "termCount(r^k)\<le>weyl_mass T"
proof -
 have rho: "0<rho" using direction by arith
 have eq: "termCount(cut_poly(int rho)(-int s)T)=termCount(r^k)"
  by (rule crossingFace_general_termCount_eq[OF mu rho face])
 have bound: "termCount(cut_poly(int rho)(-int s)T)\<le>weyl_mass T"
  by (rule cutPoly_termCount_le_mass[OF T]) (use direction in simp)
 show ?thesis using eq bound by simp
qed

section \<open>Pure Power Face Exclusion\<close>

lemma purePowerFaceExclusion_of_GGV:
 fixes P Q::"complex poly_operator" and q s rho p::nat and alpha mu::complex
 assumes H: "GGVInputs" and q: "2\<le>q" and parameter: "(q-1)*rho=q*s+1"
 and p: "prime p" and alpha: "alpha\<noteq>0" and mu: "mu\<noteq>0"
 and pair: "is_counterexample_pair P Q"
 shows "leading_form (int rho) (-int s) P\<noteq>
 [:[:mu:]:]*([:[:0,1:]:])^p*(1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^(p*q)"
proof
 assume face: "leading_form (int rho) (-int s) P=
 [:[:mu:]:]*([:[:0,1:]:])^p*(1+[:[:alpha:]:]*([:[:0,1:]:])^s*([:0,1:])^rho)^(p*q)"
 have Pf: "leading_form (int rho) (-int s) P=[:[:mu:]:]*(crossing_primitive_base alpha q rho s)^p"
   by (simp only: face crossing_primitive_base_def power_mult_distrib power_mult[symmetric]
       mult.assoc mult.commute)
 show False
 proof (cases "s=0")
   case True
   have parameters: "q=2 \<and> rho=1" using purePower_horizontal_parameters[OF q] parameter True by simp
   have horizontal: "leading_form 1 0 P=[:[:mu:]:]*(crossing_primitive_base alpha 2 1 0)^p"
     using Pf parameters True by simp
   show False by (rule horizontalFace_exclusion[OF H alpha mu p horizontal pair])
 next
   case False
   then have s: "0<s" by arith
   show False by (rule crossingFace_strict_exclusion[OF H alpha mu p q s parameter Pf pair])
 qed
qed

end
