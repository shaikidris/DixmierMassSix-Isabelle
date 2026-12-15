theory Diagonal_Binomial_Dispatch
  imports Weyl_Symbol_Contractions GGV_Companion_Theory Positive_Fourier_Rectangle
    Negative_Face_Adjacency Sparse_Polynomial_Rigidity One_Sided_Global_Affine
    Ordered_Crossing_Ratios
begin

text \<open>Degree-minimal nondivisibility, negative common-root normalization, diagonal
binomial faces, horizontal last-zero exclusion, two-root mass six, and diagonal
factor dispatch.\<close>

section \<open>Degree Minimal Nondivisibility\<close>

lemma degree_minimal_support_nonempty:
 fixes F::"complex bivariate"
 assumes F: "F\<noteq>0"
 shows "biv_support F\<noteq>{}"
proof
 assume empty: "biv_support F={}"
 have "F=0"
   by (rule biv_eqI) (use empty in \<open>auto simp: biv_support_def\<close>)
 then show False using F by contradiction
qed

lemma counterexample_diagonal_weight_eq_total_degree:
 fixes P Q::"complex poly_operator"
 assumes pair: "is_counterexample_pair P Q"
 shows "v_degree 1 1 P=int(total_degree P)"
proof -
 have dir: "is_direction 1 1" by (simp add: is_direction_def)
 have pos: "0<v_degree 1 1 P" by (rule counterexample_vDeg_pos_all_directions[OF pair dir])
 have nonzero: "leading_form 1 1 P\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF pos])
 obtain e where e: "e\<in>biv_support(leading_form 1 1 P)"
   using degree_minimal_support_nonempty[OF nonzero] by blast
 have total: "fst e+snd e=total_degree P" by (rule diagonal_face_point_total_degree[OF e])
 have weight: "pair_weight 1 1 e=v_degree 1 1 P"
   using e by (simp add: leading_form_def weighted_component_support)
 show ?thesis using total weight by (simp add: pair_weight_def)
qed

lemma totalDeg_neg_A1:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra"
 shows "total_degree(-P)=total_degree P"
proof -
 have neg: "(-P)=(\<lambda>p. smult (-1::complex) (P p))" by (rule ext) simp
 have symbol: "pbw_symbol(-P)=smult [:-1:] (pbw_symbol P)"
   by (simp only: neg; rule weyl_symbol_smult[OF P])
 have support: "biv_support(pbw_symbol(-P))=biv_support(pbw_symbol P)"
   by (simp add: symbol biv_support_def biv_coeff_smult)
 show ?thesis by (simp only: total_degree_def support)
qed

lemma degreeMinimal_swap_neg:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "is_degree_minimal_counterexample_pair Q (-P)"
proof -
 have pair: "is_counterexample_pair P Q" and least:
   "\<And>R S. is_counterexample_pair R S \<Longrightarrow> gcd(total_degree P)(total_degree Q)\<le>gcd(total_degree R)(total_degree S)"
   using minimal unfolding is_degree_minimal_counterexample_pair_def by blast+
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have swapped: "is_counterexample_pair Q (-P)" by (rule isCounterexamplePair_swap_neg[OF pair])
 show ?thesis using swapped least unfolding is_degree_minimal_counterexample_pair_def
   by (simp only: totalDeg_neg_A1[OF P] gcd.commute[of "total_degree Q" "total_degree P"]; blast)
qed

lemma degreeMinimal_totalDeg_not_dvd:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<not>total_degree P dvd total_degree Q"
proof
 assume divides: "total_degree P dvd total_degree Q"
 have pair: "is_counterexample_pair P Q" and least_gcd:
   "\<And>R S. is_counterexample_pair R S \<Longrightarrow> gcd(total_degree P)(total_degree Q)\<le>gcd(total_degree R)(total_degree S)"
   using minimal unfolding is_degree_minimal_counterexample_pair_def by blast+
 have dir: "is_direction 1 1" by (simp add: is_direction_def)
 have Ppos: "0<v_degree 1 1 P" by (rule counterexample_vDeg_pos_all_directions[OF pair dir])
 have Pweight: "v_degree 1 1 P=int(total_degree P)"
   by (rule counterexample_diagonal_weight_eq_total_degree[OF pair])
 have a: "0<total_degree P" using Ppos Pweight by simp
 let ?values="\<lambda>b::nat. \<exists>T::complex poly_operator. is_counterexample_pair P T \<and> b=total_degree T"
 have exists: "\<exists>b. ?values b" using pair by blast
 have attained: "?values(Least ?values)" by (rule LeastI_ex[OF exists])
 obtain T where pairT: "is_counterexample_pair P T" and degreeT: "Least ?values=total_degree T"
   using attained by blast
 have leastT: "total_degree T\<le>total_degree U" if "is_counterexample_pair P U" for U
 proof -
   have member: "?values(total_degree U)" using that by blast
   show ?thesis using Least_le[where P="?values", OF member] by (simp only: degreeT)
 qed
 have base: "gcd(total_degree P)(total_degree Q)=total_degree P" using divides by simp
 have lower: "total_degree P\<le>gcd(total_degree P)(total_degree T)"
   using least_gcd[OF pairT] by (simp only: base)
 have upper: "gcd(total_degree P)(total_degree T)\<le>total_degree P"
   by (rule gcd_le1_nat) (use a in auto)
 have geq: "gcd(total_degree P)(total_degree T)=total_degree P" using lower upper by arith
 have PT: "total_degree P dvd total_degree T"
   using gcd_dvd2[of "total_degree P" "total_degree T"] by (simp only: geq)
 have Tpos: "0<v_degree 1 1 T"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pairT] dir])
 have Tweight: "v_degree 1 1 T=int(total_degree T)"
   by (rule counterexample_diagonal_weight_eq_total_degree[OF isCounterexamplePair_swap_neg[OF pairT]])
 obtain m omega c where m: "0<m" and c: "c\<noteq>0" and mc: "int m=v_degree 1 1 P"
   and oc: "int omega=v_degree 1 1 T" and power:
   "(leading_form 1 1 T)^m=[:[:c:]:]*(leading_form 1 1 P)^omega"
   using counterexample_leading_faces_power_ratio[OF pairT dir] by blast
 have ma: "m=total_degree P" using mc Pweight by simp
 have ob: "omega=total_degree T" using oc Tweight by simp
 have exponent_divides: "m dvd omega" using PT by (simp only: ma ob)
 obtain nu k where nu: "nu\<noteq>0" and exponent: "omega=m*k"
   and face: "leading_form 1 1 T=[:[:nu:]:]*(leading_form 1 1 P)^k"
   using scalar_power_of_divisible_exponents[OF m c power exponent_divides] by blast
 have kp: "0<k" using exponent oc Tpos by (cases "k=0") auto
 obtain n where kn: "k=Suc n" using kp by (cases k) auto
 have weight: "v_degree 1 1 T=int(Suc n)*v_degree 1 1 P"
 proof -
   have "v_degree 1 1 T=int omega" by (rule oc[symmetric])
   also have "...=int m*int(Suc n)" by (simp only: exponent kn of_nat_mult)
   also have "...=int(Suc n)*v_degree 1 1 P" by (simp only: mc mult.commute)
   finally show ?thesis .
 qed
 have face_scalar: "leading_form 1 1 T=smult [:nu:] ((leading_form 1 1 P)^Suc n)"
   using face by (simp add: kn)
 let ?U="T-(\<lambda>p. smult nu ((P ^^ Suc n) p))"
 have pairU: "is_counterexample_pair P ?U" by (rule isCounterexamplePair_mateSubtraction[OF pairT])
 have P: "P\<in>weyl_algebra" and T: "T\<in>weyl_algebra"
   using pairT by (auto simp: is_counterexample_pair_def)
 have Pdegree: "weighted_degree 1 1 (pbw_symbol P)=bot.Value(v_degree 1 1 P)"
   by (rule weightedDegree_eq_coe_of_vDeg_pos[OF Ppos])
 have Tdegree: "weighted_degree 1 1 (pbw_symbol T)=bot.Value(int(Suc n)*v_degree 1 1 P)"
   using weightedDegree_eq_coe_of_vDeg_pos[OF Tpos] by (simp only: weight)
 have nextpositive: "0<int(Suc n)*v_degree 1 1 P" using Tpos by (simp only: weight)
 have drop: "v_degree 1 1 ?U<v_degree 1 1 T"
   using mateSubtraction_weight_drop_of_power_face[OF P T nu _ nextpositive Pdegree Tdegree face_scalar]
   by (simp only: weight; simp)
 have Uweight: "v_degree 1 1 ?U=int(total_degree ?U)"
   by (rule counterexample_diagonal_weight_eq_total_degree[OF isCounterexamplePair_swap_neg[OF pairU]])
 have decrease: "total_degree ?U<total_degree T" using drop by (simp only: Uweight Tweight; simp)
 show False using leastT[OF pairU] decrease by arith
qed

lemma degreeMinimal_totalDeg_nondivisibility:
 fixes P Q::"complex poly_operator"
 assumes minimal: "is_degree_minimal_counterexample_pair P Q"
 shows "\<not>total_degree P dvd total_degree Q \<and> \<not>total_degree Q dvd total_degree P"
proof -
 have pair: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have left: "\<not>total_degree P dvd total_degree Q"
   by (rule degreeMinimal_totalDeg_not_dvd[OF minimal])
 have right: "\<not>total_degree Q dvd total_degree P"
   using degreeMinimal_totalDeg_not_dvd[OF degreeMinimal_swap_neg[OF minimal]]
     by (simp only: totalDeg_neg_A1[OF P]; blast)
 show ?thesis using left right by blast
qed

section \<open>Diagonal Binomial Face\<close>

lemma binomial_specialized_variable:
 "(monom 1 (Suc 0)::complex poly)=[:0,1:]"
 by (simp only: monom_Suc monom_0)

lemma binomial_specialized_linear:
 "(monom 1 (Suc 0)::complex poly)-[:alpha:]=[:-alpha,1:]"
 by (simp add: binomial_specialized_variable)

lemma binomial_support_nonempty:
 fixes F::"complex bivariate"
 assumes F: "F\<noteq>0"
 shows "biv_support F\<noteq>{}"
proof
 assume empty: "biv_support F={}"
 have "F=0"
  by (rule biv_eqI) (use empty in \<open>auto simp: biv_support_def\<close>)
 then show False using F by contradiction
qed

lemma cutPoly_termCount_le_mass:
 fixes P::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and sum: "0<rho+sigma"
 shows "termCount(cut_poly rho sigma P)\<le>weyl_mass P"
proof -
 let ?F="leading_form rho sigma P"
 have subset: "sparse_support(cut_poly rho sigma P)\<subseteq>snd ` biv_support ?F"
 proof (intro subsetI)
   fix j assume j: "j\<in>sparse_support(cut_poly rho sigma P)"
   have nonzero: "poly (coeff ?F j) 1\<noteq>0" using j
     by (simp add: sparse_support_def cut_poly_coeff)
   have row: "coeff ?F j\<noteq>0"
   proof
     assume "coeff ?F j=0"
     then have "poly (coeff ?F j) 1=0" by simp
     then show False using nonzero by contradiction
   qed
   have exists: "\<exists>i. coeff(coeff ?F j) i\<noteq>0"
   proof (rule ccontr)
     assume "\<not>(\<exists>i. coeff(coeff ?F j) i\<noteq>0)"
     then have "coeff ?F j=0" by (intro poly_eqI) auto
     then show False using row by contradiction
   qed
   obtain i where coefficient: "coeff(coeff ?F j) i\<noteq>0" using exists by blast
   have member: "(i,j)\<in>biv_support ?F" using coefficient
     by (simp add: biv_support_def biv_coeff_def)
   show "j\<in>snd ` biv_support ?F" using imageI[OF member, where f=snd] by simp
 qed
 have bound: "termCount(cut_poly rho sigma P)\<le>card(snd ` biv_support ?F)"
   unfolding termCount_def by (rule card_mono) (simp, rule subset)
 have image_bound: "card(snd ` biv_support ?F)\<le>card(biv_support ?F)" by (rule card_image_le) simp
 show ?thesis
   by (rule order_trans[OF order_trans[OF bound image_bound] face_term_count_le_mass[OF P sum]])
qed

lemma positive_binomial_face_cut:
 fixes P::"complex poly_operator" and lam alpha::complex and sigma a k::nat
 assumes shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
 shows "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
proof -
 have diff: "map_poly (\<lambda>p::complex poly. poly p 1) (A-B)=
   map_poly (\<lambda>p. poly p 1) A-map_poly (\<lambda>p. poly p 1) B" for A B
   by (rule poly_eqI) (simp add: coeff_map_poly poly_diff)
 have mult: "map_poly (\<lambda>p::complex poly. poly p 1) (A*B)=
   map_poly (\<lambda>p. poly p 1) A*map_poly (\<lambda>p. poly p 1) B" for A B
   using cut_specialize_hom unfolding coefficient_hom_def by blast
 show ?thesis unfolding cut_poly_def shape
   by (simp only: mult coefficient_hom_power[OF cut_specialize_hom] diff)
     (simp add: biv_monom_def map_poly_monom poly_monom map_poly_pCons binomial_specialized_variable
         diff_pCons)
qed

lemma positive_binomial_top_face_point:
 fixes P::"complex poly_operator" and lam alpha::complex and sigma a k::nat
 assumes lam: "lam\<noteq>0" and weight: "v_degree 1 (int sigma) P=int(a+sigma*k)"
   and shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^k"
 shows "(a,k)\<in>biv_support(leading_form 1 (int sigma) P) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 (int sigma) P). snd e\<le>k)"
proof -
 let ?F="leading_form 1 (int sigma) P"
 have cut: "cut_poly 1 (int sigma) P=[:lam:]*[:-alpha,1:]^k"
   by (rule positive_binomial_face_cut[OF shape])
 have degree: "degree(cut_poly 1 (int sigma) P)=k"
   by (simp add: cut degree_mult_eq degree_power_eq lam)
 have nz: "cut_poly 1 (int sigma) P\<noteq>0" using lam by (simp add: cut)
 have top: "coeff(cut_poly 1 (int sigma) P) k\<noteq>0"
   using leading_coeff_neq_0[OF nz] by (simp only: degree; blast)
 have homogeneous: "weighted_homogeneous 1 (int sigma) (int(a+sigma*k)) ?F"
   unfolding weight[symmetric] leading_form_def by (rule weighted_component_homogeneous)
 have w: "pair_weight 1 (int sigma) (a,k)=int(a+sigma*k)" by (simp add: pair_weight_def)
 have coefficient: "coeff(cut_poly 1 (int sigma) P) k=biv_coeff ?F a k"
   unfolding cut_poly_def
     by (rule homogeneous_specialization_coeff_at_support[OF zero_less_one homogeneous w])
 have member: "(a,k)\<in>biv_support ?F" using top coefficient by (simp add: biv_support_def)
 have bounded: "snd e\<le>k" if "e\<in>biv_support ?F" for e
 proof -
   have w: "pair_weight 1 (int sigma) e=int(a+sigma*k)"
     using homogeneous that unfolding weighted_homogeneous_def by blast
   have eq: "coeff(cut_poly 1 (int sigma) P) (snd e)=biv_coeff ?F (fst e) (snd e)"
     unfolding cut_poly_def
       by (rule homogeneous_specialization_coeff_at_support[OF zero_less_one homogeneous])
          (use w in simp)
   have nonzero: "coeff(cut_poly 1 (int sigma) P) (snd e)\<noteq>0"
     using eq that by (simp add: biv_support_def)
   show ?thesis using le_degree[OF nonzero] by (simp only: degree)
 qed
 show ?thesis using member bounded by blast
qed

lemma diagonal_x_factor_vDeg:
 fixes P::"complex poly_operator" and a k::nat and lam alpha::complex
 assumes lam: "lam\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "v_degree 1 1 P=int(a+k)"
proof -
 let ?X="biv_monom (1::complex) 1 0"
 let ?Y="biv_monom (1::complex) 0 1"
 have binomial: "weighted_homogeneous 1 1 1 (?Y-[:[:alpha:]:]*?X)"
   by (rule cut_homogeneous_diff[OF cut_diagonal_Y_homogeneous
     native_homogeneous_scalar_multiple[OF cut_diagonal_X_homogeneous]])
 have Xpower: "weighted_homogeneous 1 1 (int a) (?X^a)"
   using cut_homogeneous_power[OF cut_diagonal_X_homogeneous, where k=a] by simp
 have Bpower: "weighted_homogeneous 1 1 (int k) ((?Y-[:[:alpha:]:]*?X)^k)"
   using cut_homogeneous_power[OF binomial, where k=k] by simp
 have shaped: "weighted_homogeneous 1 1 (int(a+k)) (leading_form 1 1 P)"
   using cut_homogeneous_mult[OF native_homogeneous_scalar_multiple[OF Xpower] Bpower]
   by (simp only: shape; simp)
 have cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^k"
   using positive_binomial_face_cut[where P=P and sigma=1 and a=a and k=k and lam=lam and alpha=alpha] shape
     by simp
 have nonzero: "leading_form 1 1 P\<noteq>0"
 proof
   assume "leading_form 1 1 P=0"
   then have "cut_poly 1 1 P=0" by (simp add: cut_poly_def)
   then show False using cut lam by simp
 qed
 obtain e where e: "e\<in>biv_support(leading_form 1 1 P)"
   using binomial_support_nonempty[OF nonzero] by blast
 have actual: "pair_weight 1 1 e=v_degree 1 1 P"
   using e by (simp add: leading_form_def weighted_component_support)
 have prescribed: "pair_weight 1 1 e=int(a+k)"
   using shaped e unfolding weighted_homogeneous_def by blast
 show ?thesis using actual prescribed by arith
qed

lemma diagonal_binomial_total_degree_of_weight:
 fixes P::"complex poly_operator" and n::nat
 assumes weight: "v_degree 1 1 P=int n" and face: "leading_form 1 1 P\<noteq>0"
 shows "total_degree P=n"
proof -
 obtain e where e: "e\<in>biv_support(leading_form 1 1 P)"
   using binomial_support_nonempty[OF face] by blast
 have total: "fst e+snd e=total_degree P" by (rule diagonal_face_point_total_degree[OF e])
 have actual: "pair_weight 1 1 e=int n" using e weight
   by (simp add: leading_form_def weighted_component_support)
 show ?thesis using actual total by (simp add: pair_weight_def)
qed

lemma diagonal_x_factor_mass_ge_ten:
 fixes P Q::"complex poly_operator" and a k::nat and lam alpha::complex
 assumes bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and less: "a<k" and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "10\<le>weyl_mass P"
proof -
 have weight: "v_degree 1 1 P=int(a+k)" by (rule diagonal_x_factor_vDeg[OF lam shape])
 have cut: "cut_poly 1 1 P=[:lam:]*[:-alpha,1:]^k"
   using positive_binomial_face_cut[where P=P and sigma=1 and a=a and k=k and lam=lam and alpha=alpha] shape
     by simp
 have nz: "cut_poly 1 1 P\<noteq>0" using lam by (simp add: cut)
 have face: "leading_form 1 1 P\<noteq>0" using nz by (auto simp: cut_poly_def)
 have degree: "total_degree P=a+k"
   by (rule diagonal_binomial_total_degree_of_weight[OF weight face])
 have large: "16\<le>a+k" using bound[OF pair] degree by simp
 have divides: "([:0,1:]-[:alpha:])^k dvd cut_poly 1 1 P"
   by (rule dvdI[where k="[:lam:]"]) (simp add: cut mult.commute)
 have terms: "k<termCount(cut_poly 1 1 P)" by (rule pow_dvd_imp_lt_termCount[OF nz alpha divides])
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have mass: "termCount(cut_poly 1 1 P)\<le>weyl_mass P"
   by (rule cutPoly_termCount_le_mass[OF P]) simp
 show ?thesis using less large terms mass by arith
qed


lemma diagonal_y_factor_cut:
 fixes P::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "cut_poly 1 1 P=[:lam:]*[:0,1:]^b*[:-alpha,1:]^k"
proof -
 have diff: "map_poly (\<lambda>p::complex poly. poly p 1) (A-B)=
   map_poly (\<lambda>p. poly p 1) A-map_poly (\<lambda>p. poly p 1) B" for A B
   by (rule poly_eqI) (simp add: coeff_map_poly poly_diff)
 have mult: "map_poly (\<lambda>p::complex poly. poly p 1) (A*B)=
   map_poly (\<lambda>p. poly p 1) A*map_poly (\<lambda>p. poly p 1) B" for A B
   using cut_specialize_hom unfolding coefficient_hom_def by blast
 show ?thesis unfolding cut_poly_def shape
   by (simp only: mult coefficient_hom_power[OF cut_specialize_hom] diff)
     (simp add: biv_monom_def map_poly_monom poly_monom map_poly_pCons binomial_specialized_variable
         diff_pCons)
qed

lemma diagonal_y_factor_vDeg:
 fixes P::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes lam: "lam\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "v_degree 1 1 P=int(b+k)"
proof -
 let ?X="biv_monom (1::complex) 1 0"
 let ?Y="biv_monom (1::complex) 0 1"
 have binomial: "weighted_homogeneous 1 1 1 (?Y-[:[:alpha:]:]*?X)"
   by (rule cut_homogeneous_diff[OF cut_diagonal_Y_homogeneous
     native_homogeneous_scalar_multiple[OF cut_diagonal_X_homogeneous]])
 have Ypower: "weighted_homogeneous 1 1 (int b) (?Y^b)"
   using cut_homogeneous_power[OF cut_diagonal_Y_homogeneous, where k=b] by simp
 have Bpower: "weighted_homogeneous 1 1 (int k) ((?Y-[:[:alpha:]:]*?X)^k)"
   using cut_homogeneous_power[OF binomial, where k=k] by simp
 have shaped: "weighted_homogeneous 1 1 (int(b+k)) (leading_form 1 1 P)"
   using cut_homogeneous_mult[OF native_homogeneous_scalar_multiple[OF Ypower] Bpower]
   by (simp only: shape; simp)
 have cut: "cut_poly 1 1 P=[:lam:]*[:0,1:]^b*[:-alpha,1:]^k"
   by (rule diagonal_y_factor_cut[OF shape])
 have nonzero: "leading_form 1 1 P\<noteq>0"
 proof
   assume "leading_form 1 1 P=0"
   then have "cut_poly 1 1 P=0" by (simp add: cut_poly_def)
   then show False using cut lam by simp
 qed
 obtain e where e: "e\<in>biv_support(leading_form 1 1 P)"
   using binomial_support_nonempty[OF nonzero] by blast
 have actual: "pair_weight 1 1 e=v_degree 1 1 P"
   using e by (simp add: leading_form_def weighted_component_support)
 have prescribed: "pair_weight 1 1 e=int(b+k)"
   using shaped e unfolding weighted_homogeneous_def by blast
 show ?thesis using actual prescribed by arith
qed

lemma diagonal_y_factor_totalDeg:
 fixes P::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes k: "1\<le>k" and lam: "lam\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "total_degree P=b+k"
proof -
 have weight: "v_degree 1 1 P=int(b+k)" by (rule diagonal_y_factor_vDeg[OF lam shape])
 have cut: "cut_poly 1 1 P=[:lam:]*[:0,1:]^b*[:-alpha,1:]^k"
   by (rule diagonal_y_factor_cut[OF shape])
 have nz: "cut_poly 1 1 P\<noteq>0" using lam by (simp add: cut)
 have face: "leading_form 1 1 P\<noteq>0" using nz by (auto simp: cut_poly_def)
 show ?thesis by (rule diagonal_binomial_total_degree_of_weight[OF weight face])
qed

lemma diagonal_y_factor_mass_ge_ten:
 fixes P Q::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and less: "b<k" and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "10\<le>weyl_mass P"
proof -
 have k: "1\<le>k" using less by arith
 have degree: "total_degree P=b+k" by (rule diagonal_y_factor_totalDeg[OF k lam shape])
 have large: "16\<le>b+k" using bound[OF pair] degree by simp
 have cut: "cut_poly 1 1 P=[:lam:]*[:0,1:]^b*[:-alpha,1:]^k"
   by (rule diagonal_y_factor_cut[OF shape])
 have nz: "cut_poly 1 1 P\<noteq>0" using lam by (simp add: cut)
 have divides: "([:0,1:]-[:alpha:])^k dvd cut_poly 1 1 P"
   by (rule dvdI[where k="[:lam:]*[:0,1:]^b"])
     (simp add: cut mult.assoc mult.commute mult.left_commute)
 have terms: "k<termCount(cut_poly 1 1 P)" by (rule pow_dvd_imp_lt_termCount[OF nz alpha divides])
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have mass: "termCount(cut_poly 1 1 P)\<le>weyl_mass P"
   by (rule cutPoly_termCount_le_mass[OF P]) simp
 show ?thesis using less large terms mass by arith
qed

lemma binomial_X_power_monom:
 "([:0,1:]::complex poly)^b=monom 1 b"
 using monom_altdef[where c="1::complex" and n=b] by simp

lemma diagonal_y_factor_first_face_point:
 fixes P::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "(k,b)\<in>biv_support(leading_form 1 1 P) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 1 P). fst e\<le>k)"
proof -
 let ?F="leading_form 1 1 P"
 have weight: "v_degree 1 1 P=int(b+k)" by (rule diagonal_y_factor_vDeg[OF lam shape])
 have hom: "weighted_homogeneous 1 1 (int(b+k)) ?F"
   unfolding weight[symmetric] leading_form_def by (rule weighted_component_homogeneous)
 have cut: "cut_poly 1 1 P=[:0,1:]^b*([:lam:]*[:-alpha,1:]^k)"
   using diagonal_y_factor_cut[OF shape] by (simp only: mult.assoc mult.commute mult.left_commute)
 have coefficient: "coeff(cut_poly 1 1 P) b\<noteq>0"
   using lam alpha
     by (simp add: cut binomial_X_power_monom coeff_monom_mult poly_0_coeff_0[symmetric])
 have w: "pair_weight 1 1 (k,b)=int(b+k)" by (simp add: pair_weight_def)
 have coefficient_eq: "coeff(cut_poly 1 1 P) b=biv_coeff ?F k b"
   unfolding cut_poly_def
     by (rule homogeneous_specialization_coeff_at_support[OF zero_less_one hom w])
 have member: "(k,b)\<in>biv_support ?F" using coefficient coefficient_eq by (simp add: biv_support_def)
 have bound: "fst e\<le>k" if e: "e\<in>biv_support ?F" for e
 proof -
   have ew: "pair_weight 1 1 e=int(b+k)" using hom e unfolding weighted_homogeneous_def by blast
   have ce: "coeff(cut_poly 1 1 P) (snd e)=biv_coeff ?F (fst e) (snd e)"
     unfolding cut_poly_def
       by (rule homogeneous_specialization_coeff_at_support[OF zero_less_one hom]) (use ew in simp)
   have nonzero: "coeff(cut_poly 1 1 P) (snd e)\<noteq>0" using e ce by (simp add: biv_support_def)
   have low: "b\<le>snd e"
   proof (rule ccontr)
     assume "\<not>b\<le>snd e"
     then have below: "snd e<b" by arith
     have zero: "coeff(cut_poly 1 1 P) (snd e)=0"
       by (simp add: cut binomial_X_power_monom coeff_monom_mult below)
     show False using nonzero zero by contradiction
   qed
   show ?thesis using low ew by (simp add: pair_weight_def; arith)
 qed
 show ?thesis using member bound by blast
qed

section \<open>Horizontal Last Zero Exclusion\<close>

lemma preliminary_horizontal_max_y_grade_ne_zero:
 fixes P Q::"complex poly_operator"
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and e: "e\<in>biv_support(leading_form 1 0 P)"
 and maximal: "\<And>d. d\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> snd d\<le>snd e"
 shows "pair_grade e\<noteq>0"
proof
 assume zero: "pair_grade e=0"
 have diagonal: "fst e=snd e" using zero by (simp add: pair_grade_def)
 have P: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have raw: "e\<in>biv_support(pbw_symbol P)" and weight: "pair_weight 1 0 e=v_degree 1 0 P"
   using e by (auto simp: leading_form_def weighted_component_support)
 have nonempty: "biv_support(pbw_symbol P)\<noteq>{}" using raw by blast
 have bound: "pair_weight 1 0 d\<le>pair_weight 1 0 e" if d: "d\<in>biv_support(pbw_symbol P)" for d
 proof -
   have "pair_weight 1 0 d\<le>Max(pair_weight 1 0 ` biv_support(pbw_symbol P))"
     by (rule Max_ge) (simp, rule imageI[OF d])
   then show ?thesis using weight nonempty by (simp add: v_degree_def weighted_degree_def)
 qed
 have hx: "fst d\<le>fst e" if "d\<in>biv_support(pbw_symbol P)" for d
   using bound[OF that] by (simp add: pair_weight_def)
 have hy: "snd d\<le>snd e" if d: "d\<in>biv_support(pbw_symbol P)" and equal: "fst d=fst e" for d
 proof -
   have dw: "pair_weight 1 0 d=v_degree 1 0 P" using equal weight by (simp add: pair_weight_def)
   have df: "d\<in>biv_support(leading_form 1 0 P)"
     using d dw by (simp add: leading_form_def weighted_component_support)
   show ?thesis by (rule maximal[OF df])
 qed
 have direction: "is_direction 1 0" by (simp add: is_direction_def)
 have positive: "0<v_degree 1 0 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have ep: "0<fst e" using positive weight by (simp add: pair_weight_def)
 let ?T="fourier_alg_hom P"
 let ?z="(snd e,fst e)"
 have point: "?z\<in>biv_support(pbw_symbol ?T)"
   by (rule fourier_rightmost_column_endpoint_mem[OF P ep])
      (use raw hx hy in \<open>auto simp: prod.collapse\<close>)
 have bounds: "(\<forall>d\<in>biv_support(pbw_symbol ?T). snd d\<le>fst e) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol ?T). snd d=fst e \<longrightarrow> fst d\<le>snd e)"
   by (rule fourier_rightmost_column_boundary_bounds[OF P hx hy])
 have Tnonempty: "biv_support(pbw_symbol ?T)\<noteq>{}" using point by blast
 have maximal_weight: "Max(pair_weight 0 1 ` biv_support(pbw_symbol ?T))=int(fst e)"
   by (rule Max_eqI)
      (simp, use bounds in \<open>auto simp: pair_weight_def\<close>, use point
          in \<open>auto simp: pair_weight_def intro!: image_eqI\<close>)
 have zweight: "pair_weight 0 1 ?z=v_degree 0 1 ?T"
   using maximal_weight Tnonempty by (simp add: pair_weight_def v_degree_def weighted_degree_def)
 have zface: "?z\<in>biv_support(leading_form 0 1 ?T)"
   using point zweight by (simp add: leading_form_def weighted_component_support)
 have zgmax: "pair_grade d\<le>pair_grade ?z" if df: "d\<in>biv_support(leading_form 0 1 ?T)" for d
 proof -
   have dr: "d\<in>biv_support(pbw_symbol ?T)" and dw: "pair_weight 0 1 d=v_degree 0 1 ?T"
     using df by (auto simp: leading_form_def weighted_component_support)
   have dy: "snd d=fst e" using dw zweight by (simp add: pair_weight_def)
   have dx: "fst d\<le>snd e" using bounds dr dy by blast
   show ?thesis using dx by (simp add: pair_grade_def dy)
 qed
 have Fpair: "is_counterexample_pair ?T (fourier_alg_hom Q)"
   by (rule isCounterexamplePair_fourier[OF pair])
 have vertical_direction: "is_direction 0 1" by (simp add: is_direction_def)
 show False
   by (rule ggv_preliminary_no_diagonal_leading_top[OF source Fpair vertical_direction zface zgmax])
   (use diagonal ep in auto)
qed

section \<open>Negative Common Root Normalization\<close>

lemma nondividing_degrees_coprime_normalization:
 fixes a b::nat
 assumes a: "0<a" and ab: "\<not>a dvd b" and ba: "\<not>b dvd a"
 shows "\<exists>d n::nat. 1<d \<and> 1<n \<and> coprime d n \<and> a=d*gcd a b \<and> b=n*gcd a b"
proof -
 let ?g="gcd a b" let ?d="a div ?g" let ?n="b div ?g"
 have g: "0<?g" using a by simp
 have da: "?d*?g=a" by (simp only: mult.commute; rule dvd_mult_div_cancel[OF gcd_dvd1])
 have nb: "?n*?g=b" by (simp only: mult.commute; rule dvd_mult_div_cancel[OF gcd_dvd2])
 have d: "1<?d"
 proof (rule ccontr)
   assume "\<not>1<?d"
   then have dsmall: "?d\<le>1" by arith
   have dnz: "?d\<noteq>0" using da a by (cases "?d=0") auto
   have one: "?d=1" using dsmall dnz by arith
   have equal: "a=?g" using da by (simp only: one mult_1_left)
   have divisor: "a dvd b" using gcd_dvd2[of a b] by (simp only: equal[symmetric])
   show False by (rule notE[OF ab divisor])
 qed
 have n: "1<?n"
 proof (rule ccontr)
   assume "\<not>1<?n"
   then have nsmall: "?n\<le>1" by arith
   have nnz: "?n\<noteq>0" using nb ab by (cases "?n=0") auto
   have one: "?n=1" using nsmall nnz by arith
   have equal: "b=?g" using nb by (simp only: one mult_1_left)
   have divisor: "b dvd a" using gcd_dvd1[of a b] by (simp only: equal[symmetric])
   show False by (rule notE[OF ba divisor])
 qed
 have primitive: "coprime ?d ?n" by (rule div_gcd_coprime) (use a in auto)
 show ?thesis by (rule exI[where x="?d"], rule exI[where x="?n"])
   (intro conjI d n primitive da[symmetric] nb[symmetric])
qed

lemma degreeMinimal_subrectangular_negative_common_root:
 fixes P Q::"complex poly_operator" and rho s j a b u v::nat
 assumes minimal: "is_degree_minimal_counterexample_pair P Q" and rho: "0<rho"
   and direction: "is_direction(int rho)(-int s)"
   and index: "j<length(ggv_ordered_negative_face_slopes P)"
   and entry: "ggv_ordered_negative_face_slopes P!j=(of_int(-int s)/ of_int(int rho)::rat)"
   and a: "0<a" and P: "is_subrectangular_at P a b" and Q: "is_subrectangular_at Q u v"
   and proportion: "a*v=b*u"
 shows "\<exists>d n::nat. \<exists>R::complex bivariate. \<exists>nu mu::complex. \<exists>w::int.
 1<d \<and> 1<n \<and> coprime d n \<and>
 total_degree P=d*gcd(total_degree P)(total_degree Q) \<and>
 total_degree Q=n*gcd(total_degree P)(total_degree Q) \<and>
 R\<noteq>0 \<and> nu\<noteq>0 \<and> mu\<noteq>0 \<and> weighted_homogeneous (int rho) (-int s) w R \<and>
 v_degree(int rho)(-int s) P=int d*w \<and>
 leading_form(int rho)(-int s) P=[:[:nu:]:]*R^d \<and>
 leading_form(int rho)(-int s) Q=[:[:mu:]:]*R^n"
proof -
 have pair: "is_counterexample_pair P Q" using minimal
   by (simp add: is_degree_minimal_counterexample_pair_def)
 have degreeP: "0<total_degree P" using subrectangular_totalDeg_eq[OF P] a by simp
 have ab: "\<not>total_degree P dvd total_degree Q" and ba: "\<not>total_degree Q dvd total_degree P"
   using degreeMinimal_totalDeg_nondivisibility[OF minimal] by blast+
 obtain d n where d: "1<d" and n: "1<n" and primitive: "coprime d n"
   and Pd: "total_degree P=d*gcd(total_degree P)(total_degree Q)"
   and Qn: "total_degree Q=n*gcd(total_degree P)(total_degree Q)"
   using nondividing_degrees_coprime_normalization[OF degreeP ab ba] by blast
 have ratio:
   "v_degree(int rho)(-int s) Q*int(total_degree P)=v_degree(int rho)(-int s) P*int(total_degree Q)"
   by (rule counterexample_subrectangular_negative_total_degree_ratio[OF pair rho direction index entry a P Q proportion])
 have positive_g: "0<gcd(total_degree P)(total_degree Q)" using degreeP by simp
 have multiplied: "(v_degree(int rho)(-int s) Q*int d)*int(gcd(total_degree P)(total_degree Q))=
   (v_degree(int rho)(-int s) P*int n)*int(gcd(total_degree P)(total_degree Q))"
 proof -
   let ?g="int(gcd(total_degree P)(total_degree Q))"
   let ?p="v_degree(int rho)(-int s) P"
   let ?q="v_degree(int rho)(-int s) Q"
   have Pi: "int(total_degree P)=int d*?g"
     using arg_cong[where f=int, OF Pd] by (simp only: of_nat_mult)
   have Qi: "int(total_degree Q)=int n*?g"
     using arg_cong[where f=int, OF Qn] by (simp only: of_nat_mult)
   have "(?q*int d)*?g=?q*int(total_degree P)"
     using arg_cong[where f="\<lambda>z. ?q*z", OF Pi[symmetric]] by (simp only: mult.assoc)
   also have "...=?p*int(total_degree Q)" by (rule ratio)
   also have "...=(?p*int n)*?g"
     using arg_cong[where f="\<lambda>z. ?p*z", OF Qi] by (simp only: mult.assoc)
   finally show ?thesis .
 qed
 have gnz: "int(gcd(total_degree P)(total_degree Q))\<noteq>0" using positive_g by simp
 have cancelled: "v_degree(int rho)(-int s) Q*int d=v_degree(int rho)(-int s) P*int n"
   using multiplied by (simp only: mult_right_cancel[OF gnz])
 have pp: "0<v_degree(int rho)(-int s) P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have qp: "0<v_degree(int rho)(-int s) Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have cast: "int(nat(v_degree(int rho)(-int s) Q)*d)=int(nat(v_degree(int rho)(-int s) P)*n)"
   using cancelled pp qp by simp
 have normalized: "nat(v_degree(int rho)(-int s) Q)*d=nat(v_degree(int rho)(-int s) P)*n"
   using cast by (simp only: of_nat_eq_iff)
 have dn: "0<d" and nn: "0<n" using d n by arith+
 obtain R nu mu w where R: "R\<noteq>0" and nu: "nu\<noteq>0" and mu: "mu\<noteq>0"
   and homogeneous: "weighted_homogeneous(int rho)(-int s) w R"
   and weight: "v_degree(int rho)(-int s) P=int d*w"
   and Pface: "leading_form(int rho)(-int s) P=[:[:nu:]:]*R^d"
   and Qface: "leading_form(int rho)(-int s) Q=[:[:mu:]:]*R^n"
   using counterexample_leading_faces_homogeneous_common_root[OF pair direction nn dn primitive normalized]
     by blast
 show ?thesis using d n primitive Pd Qn R nu mu homogeneous weight Pface Qface by blast
qed

section \<open>Positive Binomial Top Boundary\<close>

lemma preliminary_positive_binomial_top_boundary:
 fixes P Q::"complex poly_operator" and sigma a b::nat and lam alpha::complex
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
 and sigma: "1\<le>sigma" and bp: "0<b" and lam: "lam\<noteq>0"
 and degree: "v_degree 1 (int sigma) P=int(a+sigma*b)"
 and shape: "leading_form 1 (int sigma) P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
   (biv_monom 1 0 1-[:[:alpha:]:]*(biv_monom 1 1 0)^sigma)^b"
 shows "(a,b)\<in>biv_support(pbw_symbol P) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol P). snd d\<le>b) \<and>
   (\<forall>d\<in>biv_support(pbw_symbol P). snd d=b \<longrightarrow> fst d\<le>a)"
proof -
 have data: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P) \<and>
   (\<forall>d\<in>biv_support(leading_form 1 (int sigma) P). snd d\<le>b)"
   by (rule positive_binomial_top_face_point[OF lam degree shape])
 have member: "(a,b)\<in>biv_support(leading_form 1 (int sigma) P)" using data by blast
 have raw: "(a,b)\<in>biv_support(pbw_symbol P)"
   using member by (simp add: leading_form_def weighted_component_support)
 have upper: "\<forall>d\<in>biv_support(pbw_symbol P). snd d\<le>b"
   by (rule preliminary_positive_last_point_y_bound[OF source pair sigma member _ bp])
      (use data in blast)
 have boundary: "fst d\<le>a" if d: "d\<in>biv_support(pbw_symbol P)" and height: "snd d=b" for d
 proof -
   have bound: "rationalNewtonWeight (of_int(int sigma)/ of_int(1::int)) d\<le>
     rationalNewtonWeight (of_int(int sigma)/ of_int(1::int)) (a,b)"
     using member d
       by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma="int sigma", OF zero_less_one]; blast)
   show ?thesis using bound by (simp add: rationalNewtonWeight_def height)
 qed
 show ?thesis using raw upper boundary by blast
qed

section \<open>Two Root Mass Six\<close>

lemma twoRoot_cutPoly:
 fixes T::"complex poly_operator" and lam alpha beta::complex
 assumes face: "leading_form 1 1 T=[:[:lam:]:]*(biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
 (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
 shows "cut_poly 1 1 T=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
proof -
 have mult:
   "map_poly (\<lambda>p::complex poly. poly p 1)(F*G)=map_poly (\<lambda>p. poly p 1)F*map_poly (\<lambda>p. poly p 1)G"
   for F G
  using cut_specialize_hom unfolding coefficient_hom_def by blast
 have diff:
   "map_poly (\<lambda>p::complex poly. poly p 1)(F-G)=map_poly (\<lambda>p. poly p 1)F-map_poly (\<lambda>p. poly p 1)G"
   for F G
  by (rule poly_eqI) (simp add: coeff_map_poly poly_diff)
 have power: "map_poly (\<lambda>p::complex poly. poly p 1)(F^n)=(map_poly (\<lambda>p. poly p 1)F)^n" for F n
  by (rule coefficient_hom_power[OF cut_specialize_hom])
 have scalar: "map_poly (\<lambda>p::complex poly. poly p 1)[:[:c:]:]=[:c:]" for c
  by (simp add: map_poly_pCons)
 have X: "map_poly (\<lambda>p::complex poly. poly p 1)(biv_monom 1 1 0)=1"
  by (simp add: biv_monom_def map_poly_monom map_poly_pCons poly_monom monom_0 one_pCons)
 have Y: "map_poly (\<lambda>p::complex poly. poly p 1)(biv_monom 1 0 1)=[:0,1:]"
  by (simp add: biv_monom_def map_poly_monom map_poly_pCons poly_monom monom_altdef one_pCons)
 have linear:
   "map_poly (\<lambda>p::complex poly. poly p 1)(biv_monom 1 0 1-[:[:c:]:]*biv_monom 1 1 0)=[:-c,1:]" for c
  by (simp only: diff mult scalar X Y mult_1_right; simp)
 show ?thesis by (simp only: cut_poly_def face mult power scalar linear)
qed

lemma twoRoot_cutPoly_termCount_gt_exponents:
 fixes T::"complex poly_operator" and lam alpha beta::complex
 assumes lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0" and beta: "beta\<noteq>0"
 and face: "leading_form 1 1 T=[:[:lam:]:]*(biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
 (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
 shows "u<termCount(cut_poly 1 1 T) \<and> v<termCount(cut_poly 1 1 T)"
proof -
 have shape: "cut_poly 1 1 T=[:lam:]*[:-alpha,1:]^u*[:-beta,1:]^v"
   by (rule twoRoot_cutPoly[OF face])
 have nonzero: "cut_poly 1 1 T\<noteq>0" using lam by (simp add: shape)
 have da: "([:0,1:]-[:alpha:])^u dvd cut_poly 1 1 T"
  by (rule dvdI[where k="[:lam:]*[:-beta,1:]^v"]) (simp add: shape mult_ac)
 have db: "([:0,1:]-[:beta:])^v dvd cut_poly 1 1 T"
  by (rule dvdI[where k="[:lam:]*[:-alpha,1:]^u"]) (simp add: shape mult_ac)
 show ?thesis
   using pow_dvd_imp_lt_termCount[OF nonzero alpha da] pow_dvd_imp_lt_termCount[OF nonzero beta db]
     by blast
qed

lemma twoRoot_vDeg_eq_exponent_sum:
 fixes T::"complex poly_operator" and lam alpha beta::complex
 assumes lam: "lam\<noteq>0"
 and face: "leading_form 1 1 T=[:[:lam:]:]*(biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
 (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
 shows "v_degree 1 1 T=int(u+v)"
proof -
 let ?F="leading_form 1 1 T"
 let ?A="biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0::complex bivariate"
 let ?B="biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0::complex bivariate"
 have A: "weighted_homogeneous 1 1 1 ?A"
  by (rule cut_homogeneous_diff[OF cut_diagonal_Y_homogeneous native_homogeneous_scalar_multiple[OF cut_diagonal_X_homogeneous]])
 have B: "weighted_homogeneous 1 1 1 ?B"
  by (rule cut_homogeneous_diff[OF cut_diagonal_Y_homogeneous native_homogeneous_scalar_multiple[OF cut_diagonal_X_homogeneous]])
 have Apow: "weighted_homogeneous 1 1 (int u) (?A^u)"
   using cut_homogeneous_power[OF A, where k=u] by simp
 have Bpow: "weighted_homogeneous 1 1 (int v) (?B^v)"
   using cut_homogeneous_power[OF B, where k=v] by simp
 have shape_hom: "weighted_homogeneous 1 1 (int(u+v)) ?F"
  using native_homogeneous_scalar_multiple[OF cut_homogeneous_mult[OF Apow Bpow], where c=lam]
  by (simp only: face of_nat_add mult.assoc)
 have face_hom: "weighted_homogeneous 1 1 (v_degree 1 1 T) ?F"
  unfolding leading_form_def by (rule weighted_component_homogeneous)
 have cut_nonzero: "cut_poly 1 1 T\<noteq>0" using twoRoot_cutPoly[OF face] lam by simp
 have F: "?F\<noteq>0" using cut_nonzero by (auto simp: cut_poly_def)
 have nonempty: "biv_support ?F\<noteq>{}" using F
  by (simp only: biv_support_empty_iff not_False_eq_True)
 obtain e::"nat\<times>nat" where e: "e\<in>biv_support ?F" using nonempty by blast
 have ew: "pair_weight 1 1 e=v_degree 1 1 T"
  by (rule bspec[OF face_hom[unfolded weighted_homogeneous_def] e])
 have sw: "pair_weight 1 1 e=int(u+v)"
  by (rule bspec[OF shape_hom[unfolded weighted_homogeneous_def] e])
 show ?thesis by (rule trans[OF sym[OF ew] sw])
qed

lemma twoRoot_totalDeg_eq_exponent_sum:
 fixes T::"complex poly_operator" and lam alpha beta::complex
 assumes T: "T\<in>weyl_algebra" and lam: "lam\<noteq>0" and u: "1\<le>u" and v: "1\<le>v"
 and face: "leading_form 1 1 T=[:[:lam:]:]*(biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*
 (biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
 shows "total_degree T=u+v"
proof -
 have weight: "v_degree 1 1 T=int(u+v)" by (rule twoRoot_vDeg_eq_exponent_sum[OF lam face])
 have positive: "0<v_degree 1 1 T" using weight u v by simp
 have nonzero: "leading_form 1 1 T\<noteq>0"
   by (rule global_leading_form_nonzero_of_positive_degree[OF positive])
 have nonempty: "biv_support(leading_form 1 1 T)\<noteq>{}" using nonzero
  by (simp only: biv_support_empty_iff not_False_eq_True)
 obtain e::"nat\<times>nat" where e: "e\<in>biv_support(leading_form 1 1 T)" using nonempty by blast
 have total: "fst e+snd e=total_degree T" by (rule diagonal_face_point_total_degree[OF e])
 have ew: "pair_weight 1 1 e=v_degree 1 1 T" using e
   by (simp add: leading_form_def weighted_component_support)
 have sumcast: "int(fst e+snd e)=int(u+v)" using ew weight by (simp add: pair_weight_def)
 have totalcast: "int(total_degree T)=int(u+v)" using sumcast by (simp only: total)
 show ?thesis by (rule of_nat_eq_iff[where 'a=int, THEN iffD1, OF totalcast])
qed


lemma twoRoot_massSix_contradiction_of_GGV:
 fixes P Q::"complex poly_operator"
 assumes inputs: GGVInputs and pair: "is_counterexample_pair P Q"
   and mass: "weyl_mass P\<le>6" and two: "two_root_total_symbol P"
 shows False
proof -
 obtain lam alpha beta u v where lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0" and beta: "beta\<noteq>0"
 and u: "1\<le>u" and v: "1\<le>v"
 and shape:
   "leading_form 1 1 P=biv_monom lam 0 0*(biv_monom 1 0 1-biv_monom alpha 1 0)^u*(biv_monom 1 0 1-biv_monom beta 1 0)^v"
 using two unfolding two_root_total_symbol_def by blast
 have face:
   "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^u*(biv_monom 1 0 1-[:[:beta:]:]*biv_monom 1 1 0)^v"
  using shape by (simp add: biv_mult_monom biv_monom_def monom_0 smult_monom)
 have P: "P\<in>weyl_algebra" using pair unfolding is_counterexample_pair_def by blast
 have degree: "total_degree P=u+v" by (rule twoRoot_totalDeg_eq_exponent_sum[OF P lam u v face])
 have terms: "u<termCount(cut_poly 1 1 P) \<and> v<termCount(cut_poly 1 1 P)"
  by (rule twoRoot_cutPoly_termCount_gt_exponents[OF lam alpha beta face])
 have cutmass: "termCount(cut_poly 1 1 P)\<le>weyl_mass P"
  by (rule cutPoly_termCount_le_mass[OF P]) simp
 have bound: "15<gcd(total_degree P)(total_degree Q)"
  using inputs pair unfolding GGVInputs_def GGVDegreeBoundInput_def by blast
 have positive: "0<total_degree P" using degree u v by arith
 have gcd_bound: "gcd(total_degree P)(total_degree Q)\<le>total_degree P"
  by (rule gcd_le1_nat) (use positive in arith)
 show False using bound gcd_bound degree terms cutmass mass by arith
qed

section \<open>Diagonal Factor Dispatch\<close>

lemma preliminary_diagonal_first_point_horizontal_endpoint:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and a: "0<a" and member: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and first: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> fst e\<le>a"
 shows "(a,b)\<in>biv_support(leading_form 1 0 P) \<and>
   (\<forall>e\<in>biv_support(leading_form 1 0 P). snd e\<le>b)"
proof -
 have bound: "\<forall>e\<in>biv_support(pbw_symbol P). fst e\<le>a"
   by (rule preliminary_diagonal_first_point_x_bound[OF source pair a member first])
 have raw: "(a,b)\<in>biv_support(pbw_symbol P)"
   using member by (simp add: leading_form_def weighted_component_support)
 have maximal: "\<forall>e\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 e\<le>rationalNewtonWeight 0 (a,b)"
   using bound by (simp add: rationalNewtonWeight_def)
 have horizontal: "(a,b)\<in>biv_support(leading_form 1 0 P)"
   by (simp only: leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma=0, OF zero_less_one];
     simp only: of_int_0 of_int_1 div_0; rule conjI[OF raw maximal])
 have total: "a+b=total_degree P" using diagonal_face_point_total_degree[OF member] by simp
 have last: "snd e\<le>b" if e: "e\<in>biv_support(leading_form 1 0 P)" for e
 proof -
   have face_data: "e\<in>biv_support(pbw_symbol P) \<and>
     (\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 d\<le>rationalNewtonWeight 0 e)"
     using iffD1[OF leadingForm_mem_iff_rational_slope[where P=P and rho=1 and sigma=0 and a=e, OF zero_less_one] e]
     by (simp only: of_int_0 of_int_1 div_0; blast)
   have eraw: "e\<in>biv_support(pbw_symbol P)" by (rule conjunct1[OF face_data])
   have emax: "\<forall>d\<in>biv_support(pbw_symbol P). rationalNewtonWeight 0 d\<le>rationalNewtonWeight 0 e"
     by (rule conjunct2[OF face_data])
   have at_corner: "rationalNewtonWeight 0 (a,b)\<le>rationalNewtonWeight 0 e"
     by (rule bspec[OF emax raw])
   have lower: "a\<le>fst e" using at_corner by (simp add: rationalNewtonWeight_def)
   have upper: "fst e\<le>a" using bound eraw by blast
   have equal: "fst e=a" using lower upper by arith
   have degree: "fst e+snd e\<le>a+b" using support_total_degree_bound[OF eraw] total by simp
   show ?thesis using degree equal by arith
 qed
 show ?thesis using horizontal last by blast
qed

lemma preliminary_diagonal_first_point_grade_ne_zero:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and a: "0<a" and member: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and first: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> fst e\<le>a"
 shows "pair_grade(a,b)\<noteq>0"
proof -
 have h: "(a,b)\<in>biv_support(leading_form 1 0 P)" and last:
   "\<And>e. e\<in>biv_support(leading_form 1 0 P) \<Longrightarrow> snd e\<le>snd(a,b)"
   using preliminary_diagonal_first_point_horizontal_endpoint[OF source pair a member first] by auto
 show ?thesis by (rule preliminary_horizontal_max_y_grade_ne_zero[OF source pair h last])
qed

lemma preliminary_diagonal_negative_first_point_caseAlternative:
 fixes P Q::"complex poly_operator" and a b::nat
 assumes source: "GGVPreliminaryCompanionInput" and pair: "is_counterexample_pair P Q"
   and a: "0<a" and negative: "a<b" and member: "(a,b)\<in>biv_support(leading_form 1 1 P)"
   and first: "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> fst e\<le>a"
 shows "case_alternative P"
proof -
 have horizontal: "(a,b)\<in>biv_support(leading_form 1 0 P)"
   using preliminary_diagonal_first_point_horizontal_endpoint[OF source pair a member first]
     by blast
 have grade: "pair_grade(a,b)<0" using negative by (simp add: pair_grade_def)
 show ?thesis
   by (rule preliminary_horizontal_negative_point_caseAlternative[OF source pair])
      (use horizontal grade in blast)
qed

lemma diagonal_y_factor_caseAlternative:
 fixes P Q::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and less: "b<k" and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "case_alternative P"
proof -
 have mass: "10\<le>weyl_mass P"
   by (rule diagonal_y_factor_mass_ge_ten[OF bound pair less lam alpha shape])
 have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have linear: "poly_linear P" by (rule weyl_linear[OF carrier])
 show ?thesis using mass linear by (simp add: case_alternative_def)
qed

lemma preliminary_diagonal_y_factor_complete_caseAlternative:
 fixes P Q::"complex poly_operator" and b k::nat and lam alpha::complex
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and k: "1\<le>k" and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 0 1)^b*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "case_alternative P"
proof (cases "b<k")
 case True show ?thesis
   by (rule diagonal_y_factor_caseAlternative[OF bound pair True lam alpha shape])
next
 case False
 have member: "(k,b)\<in>biv_support(leading_form 1 1 P)" and first:
   "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> fst e\<le>k"
   using diagonal_y_factor_first_face_point[OF lam alpha shape] by blast+
 have kp: "0<k" using k by arith
 have nonzero: "pair_grade(k,b)\<noteq>0"
   by (rule preliminary_diagonal_first_point_grade_ne_zero[OF source pair kp member first])
 have negative: "k<b" using False nonzero by (simp add: pair_grade_def; arith)
 show ?thesis
   by (rule preliminary_diagonal_negative_first_point_caseAlternative[OF source pair kp negative member first])
qed

lemma preliminary_diagonal_x_factor_complete_caseSplit:
 fixes P Q::"complex poly_operator" and a k::nat and lam alpha::complex
 assumes source: "GGVPreliminaryCompanionInput"
   and bound: "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 16\<le>total_degree R"
   and pair: "is_counterexample_pair P Q" and k: "1\<le>k" and lam: "lam\<noteq>0" and alpha: "alpha\<noteq>0"
   and shape: "leading_form 1 1 P=[:[:lam:]:]*(biv_monom 1 1 0)^a*
     (biv_monom 1 0 1-[:[:alpha:]:]*biv_monom 1 1 0)^k"
 shows "case_alternative P \<or> case_alternative (fourier_alg_hom P)"
proof (cases "a<k")
 case True
 have mass: "10\<le>weyl_mass P"
   by (rule diagonal_x_factor_mass_ge_ten[OF bound pair True lam alpha shape])
 have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have linear: "poly_linear P" by (rule weyl_linear[OF carrier])
 show ?thesis using mass linear by (simp add: case_alternative_def)
next
 case False
 have carrier: "P\<in>weyl_algebra" using pair by (simp add: is_counterexample_pair_def)
 have weight: "v_degree 1 1 P=int(a+k)" by (rule diagonal_x_factor_vDeg[OF lam shape])
 have member: "(a,k)\<in>biv_support(leading_form 1 1 P)" and last:
   "\<And>e. e\<in>biv_support(leading_form 1 1 P) \<Longrightarrow> snd e\<le>k"
   using positive_binomial_top_face_point[where P=P and sigma=1 and a=a and k=k and lam=lam and alpha=alpha]
     lam weight shape by simp_all
 have fm: "(k,a)\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))"
   using fourier_diagonal_point_mem[OF carrier member] by simp
 have first: "fst e\<le>k" if "e\<in>biv_support(leading_form 1 1 (fourier_alg_hom P))" for e
   using last[OF fourier_diagonal_point_preimage[OF carrier that]] by simp
 have fp: "is_counterexample_pair (fourier_alg_hom P) (fourier_alg_hom Q)"
   by (rule isCounterexamplePair_fourier[OF pair])
 have kp: "0<k" using k by arith
 have nonzero: "pair_grade(k,a)\<noteq>0"
   by (rule preliminary_diagonal_first_point_grade_ne_zero[OF source fp kp fm first])
 have negative: "k<a" using nonzero False by (simp add: pair_grade_def; arith)
 have alternative: "case_alternative (fourier_alg_hom P)"
   by (rule preliminary_diagonal_negative_first_point_caseAlternative[OF source fp kp negative fm first])
 show ?thesis using alternative by blast
qed

end
