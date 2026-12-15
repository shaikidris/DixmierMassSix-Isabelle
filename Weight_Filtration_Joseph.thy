theory Weight_Filtration_Joseph
  imports Weyl_Symbol_Contractions "HOL.Vector_Spaces" Exact_Pair_Word_Symbols
    Bivariate_Multiplicity_Ratios
begin

text \<open>Signed weight filtrations, finite filtered spanning, word-span growth and
centralizer rank, and Joseph local nilpotence chains.\<close>

section \<open>Signed Weight Filtration\<close>

definition joseph_biv_scale :: "complex \<Rightarrow> complex bivariate \<Rightarrow> complex bivariate" where
  "joseph_biv_scale c p=smult [:c:] p"

interpretation joseph_bivariate: vector_space joseph_biv_scale
proof standard
  fix a b :: complex and x y :: "complex bivariate"
  show "joseph_biv_scale a (x+y)=joseph_biv_scale a x+joseph_biv_scale a y"
    by (simp add: joseph_biv_scale_def smult_add_right)
  have add: "[:a+b:]=[:a:]+[:b:]" by simp
  show "joseph_biv_scale (a+b) x=joseph_biv_scale a x+joseph_biv_scale b x"
    by (simp only: joseph_biv_scale_def add smult_add_left)
  show "joseph_biv_scale a (joseph_biv_scale b x)=joseph_biv_scale (a*b) x"
    by (simp add: joseph_biv_scale_def mult.commute)
  show "joseph_biv_scale 1 x=x"
    by (rule biv_eqI) (simp add: joseph_biv_scale_def)
qed

definition signedWeightBelow :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex bivariate set" where
  "signedWeightBelow rho sigma b =
    {p. \<forall>u. b\<le>pair_weight rho sigma u \<longrightarrow> biv_coeff p (fst u) (snd u)=0}"

lemma signedWeightBelow_subspace:
  "joseph_bivariate.subspace (signedWeightBelow rho sigma b)"
  by (auto simp: joseph_bivariate.subspace_def signedWeightBelow_def joseph_biv_scale_def)

lemma signedWeightBelow_mono:
  assumes "b\<le>c"
  shows "signedWeightBelow rho sigma b\<subseteq>signedWeightBelow rho sigma c"
  using assms by (auto simp: signedWeightBelow_def)

lemma signedWeightBelow_component_kernel:
  "{p\<in>signedWeightBelow rho sigma (b+1). weighted_component rho sigma b p=0}=
    signedWeightBelow rho sigma b"
proof (rule set_eqI)
  fix p
  show "p\<in>{p\<in>signedWeightBelow rho sigma (b+1). weighted_component rho sigma b p=0}
      \<longleftrightarrow> p\<in>signedWeightBelow rho sigma b"
  proof
    assume p: "p\<in>{p\<in>signedWeightBelow rho sigma (b+1). weighted_component rho sigma b p=0}"
    have below: "p\<in>signedWeightBelow rho sigma (b+1)" and zero: "weighted_component rho sigma b p=0"
      using p by auto
    show "p\<in>signedWeightBelow rho sigma b"
    proof (unfold signedWeightBelow_def, intro CollectI allI impI)
      fix u assume ub: "b\<le>pair_weight rho sigma u"
      show "biv_coeff p (fst u) (snd u)=0"
      proof (cases "pair_weight rho sigma u=b")
        case True
        have "biv_coeff (weighted_component rho sigma b p) (fst u) (snd u)=0"
          using zero by simp
        then show ?thesis using True by (simp add: weighted_component_coeff)
      next
        case False
        have "b+1\<le>pair_weight rho sigma u" using ub False by arith
        then show ?thesis using below by (simp add: signedWeightBelow_def)
      qed
    qed
  next
    assume below: "p\<in>signedWeightBelow rho sigma b"
    have upper_step: "p\<in>signedWeightBelow rho sigma (b+1)"
      using signedWeightBelow_mono[where b=b and c="b+1" and rho=rho and sigma=sigma] below by auto
    have zero: "weighted_component rho sigma b p=0"
    proof (rule biv_eqI)
      fix i j
      have coeff: "pair_weight rho sigma (i,j)=b \<Longrightarrow> biv_coeff p i j=0"
        using below by (auto simp: signedWeightBelow_def)
      show "biv_coeff (weighted_component rho sigma b p) i j=biv_coeff 0 i j"
        using coeff by (auto simp: weighted_component_coeff)
    qed
    show "p\<in>{p\<in>signedWeightBelow rho sigma (b+1). weighted_component rho sigma b p=0}"
      using upper_step zero by auto
  qed
qed

definition restrictedWeightBelow :: "complex bivariate set \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex bivariate set" where
  "restrictedWeightBelow S rho sigma b=S\<inter>signedWeightBelow rho sigma b"

definition restrictedWeightComponent :: "complex bivariate set \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> complex bivariate \<Rightarrow> complex bivariate" where
  "restrictedWeightComponent S rho sigma b p=weighted_component rho sigma b p"

lemma restrictedWeightBelow_mono:
  assumes "b\<le>c"
  shows "restrictedWeightBelow S rho sigma b\<subseteq>restrictedWeightBelow S rho sigma c"
  unfolding restrictedWeightBelow_def using signedWeightBelow_mono[OF assms] by blast

lemma restrictedWeightComponent_kernel:
  "{p\<in>restrictedWeightBelow S rho sigma (b+1). restrictedWeightComponent S rho sigma b p=0}=
    restrictedWeightBelow S rho sigma b"
  using signedWeightBelow_component_kernel[of rho sigma b]
  by (auto simp: restrictedWeightBelow_def restrictedWeightComponent_def)

lemma restrictedWeightBelow_eq_bot_of_lower_bound:
  assumes S: "joseph_bivariate.subspace S"
    and hlo: "\<And>p u. p\<in>S \<Longrightarrow> pair_weight rho sigma u<b \<Longrightarrow> biv_coeff p (fst u) (snd u)=0"
  shows "restrictedWeightBelow S rho sigma b={0}"
proof (rule set_eqI)
  fix p
  have zero: "p=0" if "p\<in>restrictedWeightBelow S rho sigma b"
  proof (rule biv_eqI)
    fix i j
    have ps: "p\<in>S" and below: "p\<in>signedWeightBelow rho sigma b"
      using that by (auto simp: restrictedWeightBelow_def)
    show "biv_coeff p i j=biv_coeff 0 i j"
    proof (cases "pair_weight rho sigma (i,j)<b")
      case True
      show ?thesis using hlo[OF ps True] by simp
    next
      case False
      show ?thesis using below False by (simp add: signedWeightBelow_def)
    qed
  qed
  have zs: "0\<in>S" using S by (simp add: joseph_bivariate.subspace_def)
  show "p\<in>restrictedWeightBelow S rho sigma b \<longleftrightarrow> p\<in>{0}"
    using zero zs by (auto simp: restrictedWeightBelow_def signedWeightBelow_def)
qed

lemma restrictedWeightBelow_eq_top_of_upper_bound:
  assumes hhi: "\<And>p u. p\<in>S \<Longrightarrow> b\<le>pair_weight rho sigma u \<Longrightarrow> biv_coeff p (fst u) (snd u)=0"
  shows "restrictedWeightBelow S rho sigma b=S"
  using hhi by (auto simp: restrictedWeightBelow_def signedWeightBelow_def)

section \<open>Finite Filtered Spanning\<close>

lemma restrictedWeightBelow_subspace:
  assumes "joseph_bivariate.subspace S"
  shows "joseph_bivariate.subspace (restrictedWeightBelow S rho sigma b)"
  using assms signedWeightBelow_subspace[of rho sigma b]
  by (auto simp: joseph_bivariate.subspace_def restrictedWeightBelow_def)

lemma restricted_component_span_extension:
  fixes S A :: "complex bivariate set"
  assumes S: "joseph_bivariate.subspace S"
    and lower: "restrictedWeightBelow S rho sigma b\<subseteq>joseph_bivariate.span A"
    and t: "t\<in>restrictedWeightBelow S rho sigma (b+1)"
    and image: "\<And>p. p\<in>restrictedWeightBelow S rho sigma (b+1) \<Longrightarrow>
      \<exists>c. weighted_component rho sigma b p=
        joseph_biv_scale c (weighted_component rho sigma b t)"
  shows "restrictedWeightBelow S rho sigma (b+1)\<subseteq>joseph_bivariate.span (insert t A)"
proof
  fix p assume p: "p\<in>restrictedWeightBelow S rho sigma (b+1)"
  obtain c where c: "weighted_component rho sigma b p=
    joseph_biv_scale c (weighted_component rho sigma b t)" using image[OF p] by blast
  let ?d = "p-joseph_biv_scale c t"
  have upper: "?d\<in>restrictedWeightBelow S rho sigma (b+1)"
    by (intro joseph_bivariate.subspace_diff[OF restrictedWeightBelow_subspace[OF S]]
      p joseph_bivariate.subspace_scale[OF restrictedWeightBelow_subspace[OF S] t])
  have zero: "weighted_component rho sigma b ?d=0"
  proof (rule biv_eqI)
    fix i j
    have ce: "biv_coeff (weighted_component rho sigma b p) i j=
      biv_coeff (joseph_biv_scale c (weighted_component rho sigma b t)) i j"
      using c by (rule arg_cong)
    show "biv_coeff (weighted_component rho sigma b ?d) i j=biv_coeff 0 i j"
      using ce by (auto simp: weighted_component_coeff joseph_biv_scale_def)
  qed
  have d: "?d\<in>restrictedWeightBelow S rho sigma b"
    using upper zero restrictedWeightComponent_kernel[of S rho sigma b]
    by (auto simp: restrictedWeightComponent_def)
  have ds: "?d\<in>joseph_bivariate.span (insert t A)"
    using lower d joseph_bivariate.span_mono[of A "insert t A"] by blast
  have ts: "joseph_biv_scale c t\<in>joseph_bivariate.span (insert t A)"
    by (intro joseph_bivariate.span_scale joseph_bivariate.span_base) simp
  have "?d+joseph_biv_scale c t\<in>joseph_bivariate.span (insert t A)"
    by (rule joseph_bivariate.span_add[OF ds ts])
  then show "p\<in>joseph_bivariate.span (insert t A)" by simp
qed

lemma finite_restricted_filtration_spanning:
  fixes S :: "complex bivariate set"
  assumes S: "joseph_bivariate.subspace S"
    and bottom: "restrictedWeightBelow S rho sigma a={0}"
    and step: "\<And>k. k<n \<Longrightarrow> \<exists>t\<in>restrictedWeightBelow S rho sigma (a+int k+1).
      \<forall>p\<in>restrictedWeightBelow S rho sigma (a+int k+1). \<exists>c.
        weighted_component rho sigma (a+int k) p=
          joseph_biv_scale c (weighted_component rho sigma (a+int k) t)"
  shows "\<exists>A. finite A \<and> card A\<le>n \<and>
    restrictedWeightBelow S rho sigma (a+int n)\<subseteq>joseph_bivariate.span A"
  using step
proof (induction n)
  case 0
  show ?case by (intro exI[of _ "{}"])
    (simp add: bottom joseph_bivariate.span_zero)
next
  case (Suc n)
  obtain A where A: "finite A" "card A\<le>n"
    "restrictedWeightBelow S rho sigma (a+int n)\<subseteq>joseph_bivariate.span A"
    using Suc.IH Suc.prems by force
  obtain t where t: "t\<in>restrictedWeightBelow S rho sigma (a+int n+1)"
    and image: "\<forall>p\<in>restrictedWeightBelow S rho sigma (a+int n+1). \<exists>c.
      weighted_component rho sigma (a+int n) p=
        joseph_biv_scale c (weighted_component rho sigma (a+int n) t)"
    using Suc.prems[of n] by auto
  have subset: "restrictedWeightBelow S rho sigma (a+int (Suc n))\<subseteq>
      joseph_bivariate.span (insert t A)"
    using restricted_component_span_extension[OF S A(3) t] image
    by (simp add: algebra_simps)
  have card: "card (insert t A)\<le>Suc n" using A(1,2) by (simp add: card_insert_if)
  show ?case by (intro exI[of _ "insert t A"]) (use A card subset in auto)
qed

lemma finite_restricted_filtration_rank_le:
  fixes S :: "complex bivariate set"
  assumes S: "joseph_bivariate.subspace S"
    and bottom: "restrictedWeightBelow S rho sigma a={0}"
    and step: "\<And>k. k<n \<Longrightarrow> \<exists>t\<in>restrictedWeightBelow S rho sigma (a+int k+1).
      \<forall>p\<in>restrictedWeightBelow S rho sigma (a+int k+1). \<exists>c.
        weighted_component rho sigma (a+int k) p=
          joseph_biv_scale c (weighted_component rho sigma (a+int k) t)"
  shows "joseph_bivariate.dim (restrictedWeightBelow S rho sigma (a+int n))\<le>n"
proof -
  obtain A where A: "finite A" "card A\<le>n"
    "restrictedWeightBelow S rho sigma (a+int n)\<subseteq>joseph_bivariate.span A"
    using finite_restricted_filtration_spanning[OF S bottom step] by blast
  show ?thesis using joseph_bivariate.dim_le_card[OF A(3) A(1)] A(2) by arith
qed

section \<open>Generated Face Filtration\<close>

lemma filtered_symbol_component_eq_leadingForm:
  fixes T :: "complex poly_operator"
  assumes hb: "pbw_symbol T\<in>signedWeightBelow rho sigma (b+1)"
    and hne: "weighted_component rho sigma b (pbw_symbol T)\<noteq>0"
  shows "weighted_component rho sigma b (pbw_symbol T)=leading_form rho sigma T"
proof -
  have bound: "pair_weight rho sigma u\<le>b" if mem: "u\<in>biv_support (pbw_symbol T)" for u
  proof (rule ccontr)
    assume "\<not>pair_weight rho sigma u\<le>b"
    then have "b+1\<le>pair_weight rho sigma u" by arith
    then have "biv_coeff (pbw_symbol T) (fst u) (snd u)=0"
      using hb by (simp add: signedWeightBelow_def)
    then show False using mem by (simp add: biv_support_def)
  qed
  have degree: "weighted_degree rho sigma (pbw_symbol T)=bot.Value b"
    by (rule weighted_degree_eq_of_support_bound_component[where p="pbw_symbol T", OF bound hne])
  have vd: "v_degree rho sigma T=b" by (simp add: v_degree_def degree)
  show ?thesis by (simp only: leading_form_def vd)
qed

lemma generated_face_centralization_implies_filtered_component:
  fixes P Q T :: "complex poly_operator" and f :: "complex bivariate"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and T: "T\<in>weyl_algebra"
    and hc: "\<And>R. R\<in>weyl_algebra \<Longrightarrow> R\<in>op_adjoin {P,Q} \<Longrightarrow> biv_poisson f (leading_form rho sigma R)=0"
    and hT: "T\<in>op_adjoin {P,Q}"
    and hb: "pbw_symbol T\<in>signedWeightBelow rho sigma (b+1)"
  shows "biv_poisson f (weighted_component rho sigma b (pbw_symbol T))=0"
proof (cases "weighted_component rho sigma b (pbw_symbol T)=0")
  case True
  show ?thesis by (simp add: True biv_poisson_def)
next
  case False
  show ?thesis
    by (simp only: filtered_symbol_component_eq_leadingForm[OF hb False]) (rule hc[OF T hT])
qed

section \<open>Product Coordinate Support\<close>

lemma symbol_mul_coordinate_bounds:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and u: "u\<in>biv_support (pbw_symbol (op_comp P Q))"
  shows "\<exists>p\<in>biv_support (pbw_symbol P). \<exists>q\<in>biv_support (pbw_symbol Q).
      fst u\<le>fst p+fst q \<and> snd u\<le>snd p+snd q"
proof -
  obtain c where fc: "finite {u. c u\<noteq>0}" and pc: "finite_normal_sum {u. c u\<noteq>0} c=P"
    and sc: "biv_support (pbw_symbol P)={u. c u\<noteq>0}"
    using symbol_support_finite_expansion[OF P] by blast
  obtain d where fd: "finite {u. d u\<noteq>0}" and qc: "finite_normal_sum {u. d u\<noteq>0} d=Q"
    and sd: "biv_support (pbw_symbol Q)={u. d u\<noteq>0}"
    using symbol_support_finite_expansion[OF Q] by blast
  have pq: "pbw_symbol (op_comp P Q)=pbw_product_polynomial {u. c u\<noteq>0} {u. d u\<noteq>0} c d"
    using symbol_composition_finite_coordinates[OF fc fd, of c d] by (simp only: pc qc)
  obtain p q k where p: "p\<in>{u. c u\<noteq>0}" and q: "q\<in>{u. d u\<noteq>0}"
    and ue: "u=(fst p+fst q-k,snd p+snd q-k)"
    using pbw_product_support_witness[OF u[unfolded pq]] by blast
  have bounds: "fst u\<le>fst p+fst q \<and> snd u\<le>snd p+snd q" by (simp add: ue)
  show ?thesis unfolding sc sd by (rule bexI[of _ p], rule bexI[of _ q]) (use p q bounds in auto)
qed

lemma symbol_mul_coordinate_le:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
    and hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>c \<and> snd e\<le>d"
    and e: "e\<in>biv_support (pbw_symbol (op_comp P Q))"
  shows "fst e\<le>a+c \<and> snd e\<le>b+d"
proof -
  obtain u v where u: "u\<in>biv_support (pbw_symbol P)" and v: "v\<in>biv_support (pbw_symbol Q)"
    and bounds: "fst e\<le>fst u+fst v \<and> snd e\<le>snd u+snd v"
    using symbol_mul_coordinate_bounds[OF P Q e] by blast
  show ?thesis using bounds hP[OF u] hQ[OF v] by arith
qed

lemma joseph_weyl_power:
  "P\<in>(weyl_algebra::complex poly_operator set) \<Longrightarrow> (P^^n)\<in>weyl_algebra"
  unfolding weyl_algebra_def by (rule op_adjoin_power)

lemma joseph_symbol_identity:
  "pbw_symbol (id::complex poly_operator)=biv_monom 1 0 0"
  using pbw_symbol_normal_monomial[where a=0 and b=0 and 'a=complex]
  by (simp add: normal_monomial_def op_comp_def id_def)

lemma symbol_pow_coordinate_le:
  fixes P :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra"
    and hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
    and support_n: "e\<in>biv_support (pbw_symbol (P^^n))"
  shows "fst e\<le>n*a \<and> snd e\<le>n*b"
proof -
  have bounds: "\<forall>e. e\<in>biv_support (pbw_symbol (P^^n)) \<longrightarrow> fst e\<le>n*a \<and> snd e\<le>n*b" for n
  proof (induction n)
    case 0
    show ?case
      by (simp only: funpow_0 id_def joseph_symbol_identity[unfolded id_def]
          weighted_support_monom[OF one_neq_zero]; auto)
  next
    case (Suc n)
    show ?case
    proof (intro allI impI)
      fix e assume e: "e\<in>biv_support (pbw_symbol (P^^Suc n))"
      have power: "(P^^Suc n)=op_comp (P^^n) P"
        by (simp only: funpow_Suc_right op_comp_def o_def)
      have ih: "fst u\<le>n*a \<and> snd u\<le>n*b"
        if "u\<in>biv_support (pbw_symbol (P^^n))" for u
        using Suc.IH that by blast
      have product_support: "e\<in>biv_support (pbw_symbol (op_comp (P^^n) P))"
        using e by (simp only: power)
      have coord: "fst e\<le>n*a+a \<and> snd e\<le>n*b+b"
        by (rule symbol_mul_coordinate_le[OF joseph_weyl_power[OF P] P ih hP product_support])
      show "fst e\<le>Suc n*a \<and> snd e\<le>Suc n*b"
        using coord by (simp add: mult_Suc add.commute)
    qed
  qed
  show ?thesis by (rule mp[OF spec[OF bounds[of n], of e] support_n])
qed

lemma symbol_word_coordinate_le:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
    and hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>c \<and> snd e\<le>d"
    and e: "e\<in>biv_support (pbw_symbol (op_comp (P^^i) (Q^^j)))"
  shows "fst e\<le>i*a+j*c \<and> snd e\<le>i*b+j*d"
  by (rule symbol_mul_coordinate_le[OF joseph_weyl_power[OF P] joseph_weyl_power[OF Q]
    symbol_pow_coordinate_le[OF P hP] symbol_pow_coordinate_le[OF Q hQ] e])

section \<open>Word Span Signed Bounds\<close>

lemma span_signed_weight_abs_le:
  fixes v :: "'i \<Rightarrow> complex bivariate"
  assumes hv: "\<And>i u. u\<in>biv_support (v i) \<Longrightarrow> abs (pair_weight rho sigma u)\<le>B"
    and hp: "p\<in>joseph_bivariate.span (range v)"
  shows "\<And>u. u\<in>biv_support p \<Longrightarrow> abs (pair_weight rho sigma u)\<le>B"
proof -
  have hz: "\<forall>u. B<abs (pair_weight rho sigma u) \<longrightarrow> biv_coeff p (fst u) (snd u)=0"
    using hp
  proof (induction rule: joseph_bivariate.span_induct_alt)
    case base
    show ?case by simp
  next
    case (step c x y)
    obtain i where xi: "x=v i" using step.hyps(1) by blast
    have xz: "biv_coeff x (fst u) (snd u)=0"
      if excessive: "B<abs (pair_weight rho sigma u)" for u
    proof (rule ccontr)
      assume "biv_coeff x (fst u) (snd u)\<noteq>0"
      then have "u\<in>biv_support (v i)" by (simp add: xi biv_support_def)
      then have "abs (pair_weight rho sigma u)\<le>B" by (rule hv)
      then show False using excessive by arith
    qed
    show ?case using step.IH xz by (auto simp: joseph_biv_scale_def)
  qed
  fix u assume mem: "u\<in>biv_support p"
  show "abs (pair_weight rho sigma u)\<le>B"
  proof (rule ccontr)
    assume "\<not>abs (pair_weight rho sigma u)\<le>B"
    then have "B<abs (pair_weight rho sigma u)" by arith
    then have "biv_coeff p (fst u) (snd u)=0" using hz by blast
    then show False using mem by (simp add: biv_support_def)
  qed
qed

section \<open>Joseph Commutator Chain\<close>

primrec josephCommutatorChain :: "complex poly_operator \<Rightarrow> complex poly_operator \<Rightarrow> nat \<Rightarrow> complex poly_operator" where
  "josephCommutatorChain P R 0=R"
| "josephCommutatorChain P R (Suc n)=op_comp P (josephCommutatorChain P R n)-op_comp (josephCommutatorChain P R n) P"

lemma josephCommutatorChain_mem:
  assumes "R\<in>op_adjoin {P,Q}"
  shows "josephCommutatorChain P R n\<in>op_adjoin {P,Q}"
  using assms by (induction n) (auto intro: op_adjoin.diff op_adjoin.comp op_adjoin.generator)

lemma josephCommutatorChain_weyl:
  assumes P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
  shows "josephCommutatorChain P R n\<in>weyl_algebra"
  using R by (induction n)
    (auto simp: weyl_algebra_def intro: op_adjoin.diff op_adjoin.comp P[unfolded weyl_algebra_def])

lemma joseph_chain_zero:
  assumes P: "poly_linear P"
  shows "josephCommutatorChain P 0 n=0"
  by (induction n) (auto simp: op_comp_def fun_eq_iff poly_linear_zero_image[OF P])

lemma joseph_chain_add:
  assumes P: "poly_linear P"
  shows "josephCommutatorChain P (R+S) n=josephCommutatorChain P R n+josephCommutatorChain P S n"
  by (induction n) (auto simp: op_comp_def fun_eq_iff P[unfolded poly_linear_def] algebra_simps)

lemma joseph_linear_neg_image:
  assumes P: "poly_linear P"
  shows "P (-x)= -P x"
proof -
  have scalar: "P (smult (-1) x)=smult (-1) (P x)"
    by (rule spec[OF spec[OF conjunct2[OF P[unfolded poly_linear_def]], of "-1"], of x])
  show ?thesis using scalar by (simp only: smult_minus_left smult_1_left)
qed

lemma joseph_linear_diff_image:
  assumes P: "poly_linear P"
  shows "P (x-y)=P x-P y"
proof -
  have neg: "P (-y)= -P y" by (rule joseph_linear_neg_image[OF P])
  have add: "P (u+v)=P u+P v" for u v
    by (rule spec[OF spec[OF conjunct1[OF P[unfolded poly_linear_def]], of u], of v])
  show ?thesis
  proof -
    have "P (x-y)=P (x+(-y))" by (simp only: diff_conv_add_uminus)
    also have "...=P x+P (-y)" by (rule add)
    also have "...=P x-P y" by (simp only: neg diff_conv_add_uminus)
    finally show ?thesis .
  qed
qed

lemma joseph_chain_diff:
  assumes P: "poly_linear P"
  shows "josephCommutatorChain P (R-S) n=josephCommutatorChain P R n-josephCommutatorChain P S n"
proof -
  have decomposition: "R=S+(R-S)" by simp
  have transport: "josephCommutatorChain P R n=josephCommutatorChain P (S+(R-S)) n"
    using decomposition by (rule arg_cong)
  have sum:
    "josephCommutatorChain P R n=josephCommutatorChain P S n+josephCommutatorChain P (R-S) n"
    using transport by (simp only: joseph_chain_add[OF P])
  have cancel:
    "josephCommutatorChain P R n-josephCommutatorChain P S n=josephCommutatorChain P (R-S) n"
    by (simp only: sum) simp
  show ?thesis by (rule sym[OF cancel])
qed

lemma joseph_chain_comp:
  "josephCommutatorChain P R (n+m)=josephCommutatorChain P (josephCommutatorChain P R m) n"
  by (induction n) simp_all

lemma joseph_chain_shift:
  "josephCommutatorChain P (op_comp P R-op_comp R P) n=josephCommutatorChain P R (Suc n)"
  using joseph_chain_comp[of P R n 1] by simp

lemma joseph_two_bracket_of_terminating_chain:
  fixes P Q R :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
    and weight: "0<rho+sigma" and adjoin: "R\<in>op_adjoin {P,Q}"
    and first: "biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0"
    and terminal: "\<exists>n. josephCommutatorChain P R n=0"
  shows "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and>
    biv_poisson (leading_form rho sigma P) (leading_form rho sigma T)\<noteq>0 \<and>
    biv_poisson (leading_form rho sigma P)
      (biv_poisson (leading_form rho sigma P) (leading_form rho sigma T))=0"
proof -
  let ?B = "\<lambda>n. biv_poisson (leading_form rho sigma P)
    (leading_form rho sigma (josephCommutatorChain P R n))"
  obtain terminal_n where killed: "josephCommutatorChain P R terminal_n=0" using terminal by blast
  have zero_leading: "leading_form rho sigma (0::complex poly_operator)=0"
    by (simp only: leading_form_def pbw_symbol_zero weighted_component_zero)
  have zero_bracket: "?B terminal_n=0"
    by (simp only: killed zero_leading) (simp add: biv_poisson_def)
  have exists: "\<exists>n. ?B n=0" by (rule exI[of _ terminal_n]) (rule zero_bracket)
  let ?N = "LEAST n. ?B n=0"
  have N: "?B ?N=0" by (rule LeastI_ex[OF exists])
  have Npos: "0<?N" using N first by (cases ?N) auto
  have prev: "?B (?N-1)\<noteq>0"
  proof
    assume zero: "?B (?N-1)=0"
    have "?N\<le>?N-1"
      by (rule Least_le[where P="\<lambda>n. ?B n=0" and k="?N-1"]) (rule zero)
    then show False using Npos by arith
  qed
  let ?T = "josephCommutatorChain P R (?N-1)"
  have T: "?T\<in>weyl_algebra" by (rule josephCommutatorChain_weyl[OF P R])
  have lead: "leading_form rho sigma (op_comp P ?T-op_comp ?T P)=
    biv_poisson (leading_form rho sigma P) (leading_form rho sigma ?T)"
    using leading_form_commutator[OF T P weight prev] by blast
  have next_chain: "josephCommutatorChain P R ?N=op_comp P ?T-op_comp ?T P"
  proof -
    have index: "?N=Suc (?N-1)" using Npos by arith
    show ?thesis by (subst (1) index) (rule josephCommutatorChain.simps)
  qed
  have second: "biv_poisson (leading_form rho sigma P)
    (biv_poisson (leading_form rho sigma P) (leading_form rho sigma ?T))=0"
    using N by (simp only: next_chain lead)
  show ?thesis by (intro exI[of _ ?T] conjI T josephCommutatorChain_mem[OF adjoin] prev second)
qed

section \<open>Signed Coordinate Bounds\<close>

lemma signed_weight_abs_le_coordinates:
  assumes hx: "fst e\<le>a" and hy: "snd e\<le>b"
  shows "abs (pair_weight rho sigma e)\<le>abs rho*int a+abs sigma*int b"
proof -
  have triangle: "abs (int (fst e)*rho+int (snd e)*sigma)\<le>
      abs (int (fst e)*rho)+abs (int (snd e)*sigma)" by (rule abs_triangle_ineq)
  have xb: "abs rho*int (fst e)\<le>abs rho*int a"
    by (rule mult_left_mono) (use hx in auto)
  have yb: "abs sigma*int (snd e)\<le>abs sigma*int b"
    by (rule mult_left_mono) (use hy in auto)
  show ?thesis using triangle xb yb by (simp add: pair_weight_def abs_mult mult.commute; arith)
qed

lemma symbol_word_signed_weight_abs_le:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>a \<and> snd e\<le>b"
    and hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>c \<and> snd e\<le>d"
    and e: "e\<in>biv_support (pbw_symbol (op_comp (P^^i) (Q^^j)))"
  shows "abs (pair_weight rho sigma e)\<le>abs rho*int (i*a+j*c)+abs sigma*int (i*b+j*d)"
  using symbol_word_coordinate_le[OF P Q hP hQ e]
  by (intro signed_weight_abs_le_coordinates) auto

lemma pair_symbol_coordinate_bound_exists:
  fixes P Q :: "complex poly_operator"
  shows "\<exists>D. (\<forall>e\<in>biv_support (pbw_symbol P). fst e\<le>D \<and> snd e\<le>D) \<and>
    (\<forall>e\<in>biv_support (pbw_symbol Q). fst e\<le>D \<and> snd e\<le>D)"
proof -
  let ?I = "biv_support (pbw_symbol P)\<union>biv_support (pbw_symbol Q)"
  let ?A = "insert 0 ((\<lambda>e. max (fst e) (snd e)) ` ?I)"
  have finite: "finite ?A" by simp
  have bound: "fst e\<le>Max ?A \<and> snd e\<le>Max ?A" if "e\<in>?I" for e
  proof -
    have "max (fst e) (snd e)\<le>Max ?A" by (rule Max_ge[OF finite]) (use that in auto)
    then show ?thesis by auto
  qed
  show ?thesis by (rule exI[of _ "Max ?A"]) (use bound in auto)
qed

definition rectangular_word_symbols :: "complex poly_operator \<Rightarrow> complex poly_operator \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex bivariate set" where
  "rectangular_word_symbols P Q N M =
    (\<lambda>k. pbw_symbol (op_comp (P^^fst k) (Q^^snd k))) ` ({..<N}\<times>{..<M})"

lemma rectangular_word_span_signed_bound:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D"
    and hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D"
    and hp: "p\<in>joseph_bivariate.span (rectangular_word_symbols P Q N M)"
    and e: "e\<in>biv_support p"
  shows "abs (pair_weight rho sigma e)\<le>(abs rho+abs sigma)*int ((N+M)*D)"
proof -
  have bound: "abs (pair_weight rho sigma u)\<le>(abs rho+abs sigma)*int ((N+M)*D)"
    if "x\<in>rectangular_word_symbols P Q N M" "u\<in>biv_support x" for x u
  proof -
    have member_image: "x\<in>(\<lambda>k. pbw_symbol (op_comp (P^^fst k) (Q^^snd k))) ` ({..<N}\<times>{..<M})"
      using that(1) by (simp only: rectangular_word_symbols_def)
    obtain k where xk: "x=pbw_symbol (op_comp (P^^fst k) (Q^^snd k))"
      and k: "k\<in>{..<N}\<times>{..<M}"
      by (rule imageE[OF member_image])
    obtain i j where keq: "k=(i,j)" by (cases k) auto
    have i: "i<N" and j: "j<M" using k by (simp_all add: keq)
    have x: "x=pbw_symbol (op_comp (P^^i) (Q^^j))" using xk by (simp only: keq fst_conv snd_conv)
    have support_word: "u\<in>biv_support (pbw_symbol (op_comp (P^^i) (Q^^j)))"
      using that(2) by (simp only: x)
    have coord: "fst u\<le>i*D+j*D \<and> snd u\<le>i*D+j*D"
      by (rule symbol_word_coordinate_le[OF P Q hP hQ support_word])
    have ij: "i*D+j*D\<le>(N+M)*D"
    proof -
      have ile: "i\<le>N" and jle: "j\<le>M" using i j by arith+
      have im: "i*D\<le>N*D" by (rule mult_right_mono[OF ile]) simp
      have jm: "j*D\<le>M*D" by (rule mult_right_mono[OF jle]) simp
      show ?thesis using add_mono[OF im jm] by (simp add: distrib_right)
    qed
    have xb: "fst u\<le>(N+M)*D" by (rule order_trans[OF coord[THEN conjunct1] ij])
    have yb: "snd u\<le>(N+M)*D" by (rule order_trans[OF coord[THEN conjunct2] ij])
    have "abs (pair_weight rho sigma u)\<le>abs rho*int ((N+M)*D)+abs sigma*int ((N+M)*D)"
      by (rule signed_weight_abs_le_coordinates[OF xb yb])
    then show ?thesis by (simp add: algebra_simps)
  qed
  have hz: "\<forall>u. (abs rho+abs sigma)*int ((N+M)*D)<abs (pair_weight rho sigma u)
      \<longrightarrow> biv_coeff p (fst u) (snd u)=0"
    using hp
  proof (induction rule: joseph_bivariate.span_induct_alt)
    case base show ?case by simp
  next
    case (step c x y)
    have coeff: "biv_coeff x (fst u) (snd u)=0"
      if "(abs rho+abs sigma)*int ((N+M)*D)<abs (pair_weight rho sigma u)" for u
    proof (rule ccontr)
      assume "biv_coeff x (fst u) (snd u)\<noteq>0"
      then have "u\<in>biv_support x" by (simp add: biv_support_def)
      then have "abs (pair_weight rho sigma u)\<le>(abs rho+abs sigma)*int ((N+M)*D)"
        by (rule bound[OF step.hyps(1)])
      then show False using that by arith
    qed
    show ?case using step.IH coeff by (auto simp: joseph_biv_scale_def)
  qed
  show ?thesis
  proof (rule ccontr)
    assume "\<not>abs (pair_weight rho sigma e)\<le>(abs rho+abs sigma)*int ((N+M)*D)"
    then have "(abs rho+abs sigma)*int ((N+M)*D)<abs (pair_weight rho sigma e)" by arith
    then have "biv_coeff p (fst e) (snd e)=0" using hz by blast
    then show False using e by (simp add: biv_support_def)
  qed
qed

section \<open>Joseph Local Nilpotence\<close>

lemma joseph_chain_mul_termination_bound:
  fixes P R S :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
    and hR: "josephCommutatorChain P R n=0" and hS: "josephCommutatorChain P S m=0"
  shows "josephCommutatorChain P (op_comp R S) (n+m)=0"
proof -
  have Pl: "poly_linear P" by (rule weyl_linear[OF P])
  have all: "\<forall>n m R S. n+m=k \<longrightarrow> R\<in>weyl_algebra \<longrightarrow> S\<in>weyl_algebra \<longrightarrow>
      josephCommutatorChain P R n=0 \<longrightarrow> josephCommutatorChain P S m=0 \<longrightarrow>
      josephCommutatorChain P (op_comp R S) (n+m)=0" for k
  proof (induction k rule: less_induct)
    case (less k)
    show ?case
    proof (intro allI impI)
      fix n m and R S :: "complex poly_operator"
      assume index: "n+m=k" and R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
        and rn: "josephCommutatorChain P R n=0" and sm: "josephCommutatorChain P S m=0"
      have Rl: "poly_linear R" by (rule weyl_linear[OF R])
      show "josephCommutatorChain P (op_comp R S) (n+m)=0"
      proof (cases n)
        case 0
        have rzero: "R=0" using rn by (simp add: 0)
        have product_zero: "op_comp R S=(0::complex poly_operator)"
          by (rule ext) (simp only: op_comp_def rzero zero_fun_def)
        show ?thesis by (simp only: product_zero joseph_chain_zero[OF Pl])
      next
        case (Suc a)
        show ?thesis
        proof (cases m)
          case 0
          have szero: "S=0" using sm by (simp add: 0)
          have product_zero: "op_comp R S=(0::complex poly_operator)"
            by (rule ext) (simp only: op_comp_def szero zero_fun_def poly_linear_zero_image[OF Rl])
          show ?thesis by (simp only: product_zero joseph_chain_zero[OF Pl])
        next
          case (Suc b)
          let ?DR = "op_comp P R-op_comp R P"
          let ?DS = "op_comp P S-op_comp S P"
          have DR: "?DR\<in>weyl_algebra" and DS: "?DS\<in>weyl_algebra"
            using P R S unfolding weyl_algebra_def by (auto intro: op_adjoin.diff op_adjoin.comp)
          have drn: "josephCommutatorChain P ?DR a=0" using rn
            by (simp only: joseph_chain_shift \<open>n=Suc a\<close>)
          have dsm: "josephCommutatorChain P ?DS b=0" using sm
            by (simp only: joseph_chain_shift \<open>m=Suc b\<close>)
          have lt_left: "a+Suc b<k" using index \<open>n=Suc a\<close> \<open>m=Suc b\<close> by arith
          have lt_right: "Suc a+b<k" using index \<open>n=Suc a\<close> \<open>m=Suc b\<close> by arith
          have rn_suc: "josephCommutatorChain P R (Suc a)=0" using rn by (simp only: \<open>n=Suc a\<close>)
          have sm_suc: "josephCommutatorChain P S (Suc b)=0" using sm by (simp only: \<open>m=Suc b\<close>)
          have left: "josephCommutatorChain P (op_comp ?DR S) (a+Suc b)=0"
            by (rule less.IH[OF lt_left, rule_format, of a "Suc b" ?DR S, OF refl DR S drn sm_suc])
          have right: "josephCommutatorChain P (op_comp R ?DS) (Suc a+b)=0"
            by (rule less.IH[OF lt_right, rule_format, of "Suc a" b R ?DS, OF refl R DS rn_suc dsm])
          have same_index: "a+Suc b=Suc a+b" by arith
          have right': "josephCommutatorChain P (op_comp R ?DS) (a+Suc b)=0"
            by (simp only: same_index right)
          have leibniz: "op_comp P (op_comp R S)-op_comp (op_comp R S) P=
            op_comp ?DR S+op_comp R ?DS"
            by (rule ext) (simp add: op_comp_def joseph_linear_diff_image[OF Rl]; algebra)
          have k: "n+m=Suc (a+Suc b)" using \<open>n=Suc a\<close> \<open>m=Suc b\<close> by arith
          show ?thesis
            by (simp only: k joseph_chain_shift[symmetric] leibniz joseph_chain_add[OF Pl]
            left right' add_0)
        qed
      qed
    qed
  qed
  show ?thesis by (rule all[of "n+m", rule_format, of n m R S, OF refl R S hR hS])
qed

lemma joseph_chain_terminates_on_adjoin:
  fixes P Q R :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id" and R: "R\<in>op_adjoin {P,Q}"
  shows "\<exists>n. josephCommutatorChain P R n=0"
proof -
  have Pl: "poly_linear P" by (rule weyl_linear[OF P])
  have carrier: "op_adjoin {P,Q}\<subseteq>weyl_algebra"
    by (rule weyl_nested_adjoin) (use P Q in auto)
  have extend: "josephCommutatorChain P T (n+m)=0" if "josephCommutatorChain P T m=0" for T n m
    by (simp only: joseph_chain_comp that joseph_chain_zero[OF Pl])
  show ?thesis using R
  proof (induction rule: op_adjoin.induct)
    case (generator T)
    have p: "josephCommutatorChain P P 1=0" by simp
    have neg_exact: "-(op_comp Q P-op_comp P Q)= -id" using exact by (rule arg_cong)
    have reverse: "op_comp P Q-op_comp Q P= -id" using neg_exact by (simp only: minus_diff_eq)
    have q: "josephCommutatorChain P Q 2=0"
      by (simp only: numeral_2_eq_2 josephCommutatorChain.simps reverse)
        (simp add: op_comp_def fun_eq_iff joseph_linear_neg_image[OF Pl]
            poly_linear_zero_image[OF Pl])
    have alternatives: "T=P \<or> T=Q" using generator.hyps by simp
    show ?case
    proof (cases "T=P")
      case True
      show ?thesis by (rule exI[of _ 1]) (simp only: True p)
    next
      case False
      have tq: "T=Q" using alternatives False by blast
      show ?thesis by (rule exI[of _ 2]) (simp only: tq q)
    qed
  next
    case (scalar c)
    have "josephCommutatorChain P (op_scalar c) 1=0"
      using Pl by (auto simp: op_comp_def op_scalar_def fun_eq_iff poly_linear_def)
    then show ?case by blast
  next
    case (add T U)
    obtain n m where n: "josephCommutatorChain P T n=0" and m: "josephCommutatorChain P U m=0"
      using add.IH by blast
    have tn: "josephCommutatorChain P T (n+m)=0" using extend[OF n, of m] by (simp add: add.commute)
    have um: "josephCommutatorChain P U (n+m)=0" by (rule extend[OF m])
    show ?case by (intro exI[of _ "n+m"]) (simp only: joseph_chain_add[OF Pl] tn um add_0)
  next
    case (diff T U)
    obtain n m where n: "josephCommutatorChain P T n=0" and m: "josephCommutatorChain P U m=0"
      using diff.IH by blast
    have tn: "josephCommutatorChain P T (n+m)=0" using extend[OF n, of m] by (simp add: add.commute)
    have um: "josephCommutatorChain P U (n+m)=0" by (rule extend[OF m])
    show ?case by (intro exI[of _ "n+m"]) (simp only: joseph_chain_diff[OF Pl] tn um diff_self)
  next
    case (comp T U)
    obtain n m where n: "josephCommutatorChain P T n=0" and m: "josephCommutatorChain P U m=0"
      using comp.IH by blast
    have T: "T\<in>weyl_algebra" and U: "U\<in>weyl_algebra" using comp.hyps carrier by blast+
    show ?case by (intro exI[of _ "n+m"]) (rule joseph_chain_mul_termination_bound[OF P T U n m])
  qed
qed

lemma joseph_two_bracket_of_generated_nonzero_bracket:
  fixes P Q R :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and R: "R\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id" and weight: "0<rho+sigma"
    and adjoin: "R\<in>op_adjoin {P,Q}"
    and first: "biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0"
  shows "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and>
    biv_poisson (leading_form rho sigma P) (leading_form rho sigma T)\<noteq>0 \<and>
    biv_poisson (leading_form rho sigma P)
      (biv_poisson (leading_form rho sigma P) (leading_form rho sigma T))=0"
  by (rule joseph_two_bracket_of_terminating_chain[OF P R weight adjoin first
    joseph_chain_terminates_on_adjoin[OF P Q exact adjoin]])

section \<open>Word Symbol Growth\<close>

lemma exact_word_carrier:
  assumes "P\<in>weyl_algebra" "Q\<in>weyl_algebra"
  shows "op_comp (P^^i) (Q^^j)\<in>weyl_algebra"
  using assms unfolding weyl_algebra_def by (intro op_adjoin.comp op_adjoin_power)

lemma exact_pair_word_symbols_coefficients_zero:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
    and finite: "finite S"
    and relation: "(\<Sum>d\<in>S. smult [:c d:] (pbw_symbol (op_comp (P^^fst d) (Q^^snd d))))=0"
    and member: "d\<in>S"
  shows "c d=0"
proof -
  let ?T = "\<lambda>d. \<lambda>r. smult (c d) (op_comp (P^^fst d) (Q^^snd d) r)"
  have words: "op_comp (P^^fst d) (Q^^snd d)\<in>weyl_algebra" for d
    by (rule exact_word_carrier[OF P Q])
  have carriers: "?T d\<in>weyl_algebra" for d by (rule weyl_scalar_closed[OF words])
  have sumcarrier: "(\<Sum>d\<in>S. ?T d)\<in>weyl_algebra" by (rule weyl_sum_closed) (rule carriers)
  have symbolzero: "pbw_symbol (\<Sum>d\<in>S. ?T d)=0"
    by (simp only: weyl_symbol_sum[OF finite carriers] weyl_symbol_smult[OF words] relation)
  have zero: "(\<Sum>d\<in>S. ?T d)=0"
    by (rule weyl_symbol_injective[OF sumcarrier]) (simp_all add: weyl_algebra_def symbolzero)
  show ?thesis
    by (rule exact_pair_words_linearIndependent[OF weyl_linear[OF P] weyl_linear[OF Q] exact finite zero member])
qed

lemma exact_pair_word_symbol_index_injective:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "inj (\<lambda>d::nat\<times>nat. pbw_symbol (op_comp (P^^fst d) (Q^^snd d)))"
proof (rule injI)
  fix d e :: "nat\<times>nat"
  assume equal: "pbw_symbol (op_comp (P^^fst d) (Q^^snd d))=pbw_symbol (op_comp (P^^fst e) (Q^^snd e))"
  have opeq: "op_comp (P^^fst d) (Q^^snd d)=op_comp (P^^fst e) (Q^^snd e)"
    by (rule weyl_symbol_injective[OF exact_word_carrier[OF P Q] exact_word_carrier[OF P Q] equal])
  have evaluated: "wordEvaluation P Q (biv_monom 1 (fst d) (snd d))=
    wordEvaluation P Q (biv_monom 1 (fst e) (snd e))"
    by (simp only: wordEvaluation_monomial smult_1_left opeq)
  have polyeq: "biv_monom (1::complex) (fst d) (snd d)=biv_monom 1 (fst e) (snd e)"
    by (rule injD[OF wordEvaluation_injective[OF weyl_linear[OF P] weyl_linear[OF Q] exact] evaluated])
  note coefficient = arg_cong[OF polyeq, where f="\<lambda>p. biv_coeff p (fst d) (snd d)"]
  show "d=e" using coefficient by (auto simp: prod_eq_iff split: if_splits)
qed

lemma exact_pair_rectangular_word_symbols_linearIndependent:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "joseph_bivariate.independent (rectangular_word_symbols P Q N M)"
proof -
  let ?I = "{..<N}\<times>{..<M}"
  let ?v = "\<lambda>d. pbw_symbol (op_comp (P^^fst d) (Q^^snd d))"
  have injective: "inj_on ?v ?I"
    by (rule inj_on_subset[OF exact_pair_word_symbol_index_injective[OF P Q exact]]) simp
  show ?thesis
  proof (rule joseph_bivariate.independent_if_scalars_zero)
    show "finite (rectangular_word_symbols P Q N M)" by (simp add: rectangular_word_symbols_def)
    fix c x
    assume relation: "(\<Sum>x\<in>rectangular_word_symbols P Q N M. joseph_biv_scale (c x) x)=0"
      and member: "x\<in>rectangular_word_symbols P Q N M"
    obtain d where d: "d\<in>?I" and x: "x=?v d" using member
      unfolding rectangular_word_symbols_def by blast
    have reindexed: "(\<Sum>d\<in>?I. smult [:c (?v d):] (?v d))=0"
      using relation
        by (simp only: rectangular_word_symbols_def sum.reindex[OF injective] comp_def
            joseph_biv_scale_def)
    have "c (?v d)=0"
      by (rule exact_pair_word_symbols_coefficients_zero[OF P Q exact _ reindexed d]) simp
    then show "c x=0" by (simp only: x)
  qed
qed

lemma exact_pair_rectangular_word_symbols_finrank:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
  shows "joseph_bivariate.dim (joseph_bivariate.span (rectangular_word_symbols P Q N M))=N*M"
proof -
  have independent: "joseph_bivariate.independent (rectangular_word_symbols P Q N M)"
    by (rule exact_pair_rectangular_word_symbols_linearIndependent[OF P Q exact])
  have injective: "inj_on (\<lambda>d::nat\<times>nat. pbw_symbol (op_comp (P^^fst d) (Q^^snd d))) ({..<N}\<times>{..<M})"
    by (rule inj_on_subset[OF exact_pair_word_symbol_index_injective[OF P Q exact]]) simp
  show ?thesis by (simp only: joseph_bivariate.dim_span_eq_card_independent[OF independent])
    (simp add: rectangular_word_symbols_def card_image[OF injective])
qed

section \<open>Word Symbol Span Recovery\<close>

lemma normal_ordered_word_mem_adjoin:
  "op_comp (P^^i) (Q^^j)\<in>op_adjoin {P,Q}"
  by (intro op_adjoin.comp op_adjoin_power op_adjoin.generator) auto

lemma rectangular_word_symbol_span_recovery:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hp: "p\<in>joseph_bivariate.span (rectangular_word_symbols P Q N M)"
  shows "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and> pbw_symbol T=p"
proof -
  have nested: "op_adjoin {P,Q}\<subseteq>weyl_algebra"
    by (rule weyl_nested_adjoin) (use P Q in auto)
  have generator: "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and> pbw_symbol T=x"
    if "x\<in>rectangular_word_symbols P Q N M" for x
  proof -
    have member_image: "x\<in>(\<lambda>k. pbw_symbol (op_comp (P^^fst k) (Q^^snd k))) ` ({..<N}\<times>{..<M})"
      using that by (simp only: rectangular_word_symbols_def)
    obtain k where xk: "x=pbw_symbol (op_comp (P^^fst k) (Q^^snd k))"
      and k: "k\<in>{..<N}\<times>{..<M}"
      by (rule imageE[OF member_image])
    obtain i j where keq: "k=(i,j)" by (cases k) auto
    have x: "x=pbw_symbol (op_comp (P^^i) (Q^^j))" using xk by (simp only: keq fst_conv snd_conv)
    have mem: "op_comp (P^^i) (Q^^j)\<in>op_adjoin {P,Q}"
      by (rule normal_ordered_word_mem_adjoin)
    show ?thesis by (intro exI[of _ "op_comp (P^^i) (Q^^j)"] conjI)
      (use mem nested x in auto)
  qed
  show ?thesis using hp
  proof (induction rule: joseph_bivariate.span_induct_alt)
    case base
    have zero_weyl: "(0::complex poly_operator)\<in>weyl_algebra"
      unfolding weyl_algebra_def by (rule op_adjoin_zero)
    have zero_adjoin: "(0::complex poly_operator)\<in>op_adjoin {P,Q}"
      by (rule op_adjoin_zero)
    have zero_symbol: "pbw_symbol (0::complex poly_operator)=(0::complex bivariate)"
      by (rule pbw_symbol_zero)
    show ?case by (intro exI[of _ "0::complex poly_operator"] conjI
      zero_weyl zero_adjoin zero_symbol)
  next
    case (step c x y)
    obtain T where T: "T\<in>weyl_algebra" "T\<in>op_adjoin {P,Q}" "pbw_symbol T=x"
      using generator[OF step.hyps(1)] by blast
    obtain U where U: "U\<in>weyl_algebra" "U\<in>op_adjoin {P,Q}" "pbw_symbol U=y"
      using step.IH by blast
    let ?S = "\<lambda>r. smult c (T r)"
    have S: "?S\<in>weyl_algebra" by (rule weyl_scalar_closed[OF T(1)])
    have adjoin: "?S+U\<in>op_adjoin {P,Q}"
      by (intro op_adjoin.add op_adjoin_smult T(2) U(2))
    have carrier: "?S+U\<in>weyl_algebra"
      using S U(1) unfolding weyl_algebra_def by (rule op_adjoin.add)
    have symbol: "pbw_symbol (?S+U)=joseph_biv_scale c x+y"
      by (simp only: weyl_symbol_add[OF S U(1)] weyl_symbol_smult[OF T(1)]
          T(3) U(3) joseph_biv_scale_def)
    show ?case by (intro exI[of _ "?S+U"] conjI carrier adjoin symbol)
  qed
qed

section \<open>Filtered Centralizer Component\<close>

lemma filtered_centralizer_component_representative:
  fixes S :: "complex bivariate set" and f :: "complex bivariate"
  assumes S: "joseph_bivariate.subspace S"
    and hf: "weighted_homogeneous rho sigma m f" and hfne: "f\<noteq>0" and hm: "m\<noteq>0"
    and hc: "\<And>p. p\<in>restrictedWeightBelow S rho sigma (b+1) \<Longrightarrow>
      biv_poisson f (weighted_component rho sigma b p)=0"
  shows "\<exists>t\<in>restrictedWeightBelow S rho sigma (b+1).
    \<forall>p\<in>restrictedWeightBelow S rho sigma (b+1). \<exists>c.
      weighted_component rho sigma b p=
        joseph_biv_scale c (weighted_component rho sigma b t)"
proof (cases "\<exists>t\<in>restrictedWeightBelow S rho sigma (b+1). weighted_component rho sigma b t\<noteq>0")
  case True
  then obtain t where t: "t\<in>restrictedWeightBelow S rho sigma (b+1)"
    and nz: "weighted_component rho sigma b t\<noteq>0" by blast
  have ratio: "\<exists>c. weighted_component rho sigma b p=
      joseph_biv_scale c (weighted_component rho sigma b t)"
    if p: "p\<in>restrictedWeightBelow S rho sigma (b+1)" for p
  proof -
    obtain c where c: "weighted_component rho sigma b p=
        [:[:c:]:]*weighted_component rho sigma b t"
      using homogeneous_poisson_centralizer_scalar_ratio[OF hf
        weighted_component_homogeneous weighted_component_homogeneous hfne hm nz hc[OF p] hc[OF t]]
          by blast
    show ?thesis by (intro exI[of _ c]) (use c in \<open>simp add: joseph_biv_scale_def\<close>)
  qed
  show ?thesis using t ratio by blast
next
  case False
  have z: "0\<in>restrictedWeightBelow S rho sigma (b+1)"
    using S
      by (auto simp: restrictedWeightBelow_def signedWeightBelow_def joseph_bivariate.subspace_def)
  show ?thesis by (intro bexI[of _ 0] z)
    (use False in \<open>auto simp: joseph_biv_scale_def\<close>)
qed

lemma filtered_centralizer_finrank_le_interval:
  fixes S :: "complex bivariate set" and f :: "complex bivariate"
  assumes S: "joseph_bivariate.subspace S"
    and hf: "weighted_homogeneous rho sigma m f" and hfne: "f\<noteq>0" and hm: "m\<noteq>0"
    and hlo: "\<And>p u. p\<in>S \<Longrightarrow> pair_weight rho sigma u<b \<Longrightarrow>
      biv_coeff p (fst u) (snd u)=0"
    and hhi: "\<And>p u. p\<in>S \<Longrightarrow> b+int N\<le>pair_weight rho sigma u \<Longrightarrow>
      biv_coeff p (fst u) (snd u)=0"
    and hc: "\<And>i p. p\<in>restrictedWeightBelow S rho sigma (b+int i+1) \<Longrightarrow>
      biv_poisson f (weighted_component rho sigma (b+int i) p)=0"
  shows "joseph_bivariate.dim S\<le>N"
proof -
  have bottom: "restrictedWeightBelow S rho sigma b={0}"
    by (rule restrictedWeightBelow_eq_bot_of_lower_bound[OF S hlo])
  have top: "restrictedWeightBelow S rho sigma (b+int N)=S"
    by (rule restrictedWeightBelow_eq_top_of_upper_bound[OF hhi])
  have step: "\<exists>t\<in>restrictedWeightBelow S rho sigma (b+int k+1).
      \<forall>p\<in>restrictedWeightBelow S rho sigma (b+int k+1). \<exists>c.
        weighted_component rho sigma (b+int k) p=
          joseph_biv_scale c (weighted_component rho sigma (b+int k) t)" for k
    by (rule filtered_centralizer_component_representative[OF S hf hfne hm hc])
  show ?thesis using finite_restricted_filtration_rank_le[OF S bottom, of N] step
    by (simp only: top)
qed

lemma filtered_centralizer_finrank_le_abs_interval:
  fixes S :: "complex bivariate set" and f :: "complex bivariate"
  assumes S: "joseph_bivariate.subspace S"
    and hf: "weighted_homogeneous rho sigma m f" and hfne: "f\<noteq>0" and hm: "m\<noteq>0"
    and bound: "\<And>p u. p\<in>S \<Longrightarrow> u\<in>biv_support p \<Longrightarrow>
      abs (pair_weight rho sigma u)\<le>int B"
    and hc: "\<And>b p. p\<in>restrictedWeightBelow S rho sigma (b+1) \<Longrightarrow>
      biv_poisson f (weighted_component rho sigma b p)=0"
  shows "joseph_bivariate.dim S\<le>2*B+1"
proof -
  have lo: "biv_coeff p (fst u) (snd u)=0"
    if "p\<in>S" "pair_weight rho sigma u< -int B" for p u
  proof (rule ccontr)
    assume "biv_coeff p (fst u) (snd u)\<noteq>0"
    then have "u\<in>biv_support p" by (simp add: biv_support_def)
    then have "abs (pair_weight rho sigma u)\<le>int B" by (rule bound[OF that(1)])
    then show False using that(2) by arith
  qed
  have hi: "biv_coeff p (fst u) (snd u)=0"
    if "p\<in>S" "int B+1\<le>pair_weight rho sigma u" for p u
  proof (rule ccontr)
    assume "biv_coeff p (fst u) (snd u)\<noteq>0"
    then have "u\<in>biv_support p" by (simp add: biv_support_def)
    then have "abs (pair_weight rho sigma u)\<le>int B" by (rule bound[OF that(1)])
    then show False using that(2) by arith
  qed
  have bottom: "restrictedWeightBelow S rho sigma (-int B)={0}"
    by (rule restrictedWeightBelow_eq_bot_of_lower_bound[OF S lo])
  have top: "restrictedWeightBelow S rho sigma (-int B+int (2*B+1))=S"
    using restrictedWeightBelow_eq_top_of_upper_bound[OF hi]
    by (simp add: algebra_simps)
  have step: "\<exists>t\<in>restrictedWeightBelow S rho sigma (-int B+int k+1).
      \<forall>p\<in>restrictedWeightBelow S rho sigma (-int B+int k+1). \<exists>c.
        weighted_component rho sigma (-int B+int k) p=
          joseph_biv_scale c (weighted_component rho sigma (-int B+int k) t)" for k
    by (rule filtered_centralizer_component_representative[OF S hf hfne hm hc])
  show ?thesis using finite_restricted_filtration_rank_le[OF S bottom, of "2*B+1"] step
    by (simp only: top)
qed

lemma filtered_centralizer_component_finrank_le_one:
  fixes S :: "complex bivariate set" and f :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hfne: "f\<noteq>0" and hm: "m\<noteq>0"
    and hc: "\<And>p. p\<in>restrictedWeightBelow S rho sigma (b+1) \<Longrightarrow>
      biv_poisson f (weighted_component rho sigma b p)=0"
  shows "joseph_bivariate.dim (weighted_component rho sigma b ` restrictedWeightBelow S rho sigma (b+1))\<le>1"
proof -
  let ?A = "weighted_component rho sigma b ` restrictedWeightBelow S rho sigma (b+1)"
  show ?thesis
  proof (cases "\<exists>h\<in>?A. h\<noteq>0")
    case True
    then obtain h where hA: "h\<in>?A" and hnz: "h\<noteq>0" by blast
    obtain q where q: "q\<in>restrictedWeightBelow S rho sigma (b+1)"
      and heq: "h=weighted_component rho sigma b q" using hA by blast
    have hhom: "weighted_homogeneous rho sigma b h"
      by (simp only: heq) (rule weighted_component_homogeneous)
    have hcentral: "biv_poisson f h=0" by (simp only: heq) (rule hc[OF q])
    have subset: "?A\<subseteq>joseph_bivariate.span {h}"
    proof
      fix g assume gA: "g\<in>?A"
      obtain p where p: "p\<in>restrictedWeightBelow S rho sigma (b+1)"
        and geq: "g=weighted_component rho sigma b p" using gA by blast
      have ghom: "weighted_homogeneous rho sigma b g"
        by (simp only: geq) (rule weighted_component_homogeneous)
      have gcentral: "biv_poisson f g=0" by (simp only: geq) (rule hc[OF p])
      obtain c where ratio: "g=[:[:c:]:]*h"
        using homogeneous_poisson_centralizer_scalar_ratio[OF hf ghom hhom hfne hm hnz gcentral hcentral]
          by blast
      have scale: "g=joseph_biv_scale c h" using ratio by (simp add: joseph_biv_scale_def)
      show "g\<in>joseph_bivariate.span {h}"
        using joseph_bivariate.span_scale[OF joseph_bivariate.span_base[of h "{h}"], of c] scale
          by simp
    qed
    show ?thesis using joseph_bivariate.dim_le_card[OF subset] by simp
  next
    case False
    have subset: "?A\<subseteq>joseph_bivariate.span {0}"
      using False joseph_bivariate.span_zero[of "{0}"] by auto
    show ?thesis using joseph_bivariate.dim_le_card[OF subset] by simp
  qed
qed

section \<open>Word Span Centralizer Rank\<close>

lemma rectangular_word_span_centralizer_rank:
  fixes P Q :: "complex poly_operator" and f :: "complex bivariate"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and hf: "weighted_homogeneous rho sigma m f" and hfne: "f\<noteq>0" and hm: "m\<noteq>0"
    and hc: "\<And>R. R\<in>weyl_algebra \<Longrightarrow> R\<in>op_adjoin {P,Q} \<Longrightarrow>
      biv_poisson f (leading_form rho sigma R)=0"
    and hb: "\<And>p u. p\<in>joseph_bivariate.span (rectangular_word_symbols P Q N M) \<Longrightarrow>
      u\<in>biv_support p \<Longrightarrow> abs (pair_weight rho sigma u)\<le>int B"
  shows "joseph_bivariate.dim (joseph_bivariate.span (rectangular_word_symbols P Q N M))\<le>2*B+1"
proof -
  let ?S = "joseph_bivariate.span (rectangular_word_symbols P Q N M)"
  have filtered: "biv_poisson f (weighted_component rho sigma b p)=0"
    if p: "p\<in>restrictedWeightBelow ?S rho sigma (b+1)" for b p
  proof -
    have ps: "p\<in>?S" and below: "p\<in>signedWeightBelow rho sigma (b+1)"
      using p by (auto simp: restrictedWeightBelow_def)
    obtain T where T: "T\<in>weyl_algebra" "T\<in>op_adjoin {P,Q}" "pbw_symbol T=p"
      using rectangular_word_symbol_span_recovery[OF P Q ps] by blast
    have "pbw_symbol T\<in>signedWeightBelow rho sigma (b+1)" using below T(3) by simp
    then show ?thesis
      using generated_face_centralization_implies_filtered_component[OF P Q T(1) hc T(2)]
      by (simp only: T(3))
  qed
  show ?thesis by (rule filtered_centralizer_finrank_le_abs_interval[OF
    joseph_bivariate.subspace_span hf hfne hm hb filtered])
qed

lemma joseph_quadratic_word_rank_exceeds_interval:
  "2*(2*(4*C+2)*C)+1<(4*C+2)*(4*C+2)" for C :: nat
proof -
  have equal: "(4*C+2)*(4*C+2)=2*(2*(4*C+2)*C)+1+(8*C+3)"
    by (simp add: algebra_simps)
  show ?thesis using equal by arith
qed

section \<open>Joseph Initial Witness\<close>

lemma generated_nonzero_leading_bracket_exists:
  fixes P Q :: "complex poly_operator" and f :: "complex bivariate"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
    and hf: "weighted_homogeneous rho sigma m f" and hfne: "f\<noteq>0" and hm: "m\<noteq>0"
  shows "\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
    biv_poisson f (leading_form rho sigma R)\<noteq>0"
proof (rule ccontr)
  assume no: "\<not>(\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
    biv_poisson f (leading_form rho sigma R)\<noteq>0)"
  have central: "biv_poisson f (leading_form rho sigma R)=0"
    if "R\<in>weyl_algebra" "R\<in>op_adjoin {P,Q}" for R using no that by blast
  obtain D where pbound: "\<forall>e\<in>biv_support (pbw_symbol P). fst e\<le>D \<and> snd e\<le>D"
    and qbound: "\<forall>e\<in>biv_support (pbw_symbol Q). fst e\<le>D \<and> snd e\<le>D"
    using pair_symbol_coordinate_bound_exists[of P Q] by blast
  let ?C = "(nat (abs rho)+nat (abs sigma))*D"
  let ?N = "4*?C+2"
  let ?B = "2*?N*?C"
  have scalar_bound: "(abs rho+abs sigma)*int ((?N+?N)*D)=int ?B"
    by (simp add: algebra_simps)
  have hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D"
    using pbound by blast
  have hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D"
    using qbound by blast
  have bound: "abs (pair_weight rho sigma u)\<le>int ?B"
    if p: "p\<in>joseph_bivariate.span (rectangular_word_symbols P Q ?N ?N)"
      and u: "u\<in>biv_support p" for p u
    using rectangular_word_span_signed_bound[OF P Q hP hQ p u, where rho=rho and sigma=sigma]
      scalar_bound by simp
  have upper:
    "joseph_bivariate.dim (joseph_bivariate.span (rectangular_word_symbols P Q ?N ?N))\<le>2*?B+1"
    by (rule rectangular_word_span_centralizer_rank[OF P Q hf hfne hm central bound])
  have lower:
    "joseph_bivariate.dim (joseph_bivariate.span (rectangular_word_symbols P Q ?N ?N))=?N*?N"
    by (rule exact_pair_rectangular_word_symbols_finrank[OF P Q exact])
  show False using upper lower joseph_quadratic_word_rank_exceeds_interval[of ?C] by arith
qed

lemma joseph_two_bracket_exists_of_positive_degree:
  fixes P Q :: "complex poly_operator"
  assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
    and weight: "0<rho+sigma" and degree: "0<v_degree rho sigma P"
  shows "\<exists>T. T\<in>weyl_algebra \<and> T\<in>op_adjoin {P,Q} \<and>
    biv_poisson (leading_form rho sigma P) (leading_form rho sigma T)\<noteq>0 \<and>
    biv_poisson (leading_form rho sigma P)
      (biv_poisson (leading_form rho sigma P) (leading_form rho sigma T))=0"
proof -
  have pd: "weighted_degree rho sigma (pbw_symbol P)=bot.Value (v_degree rho sigma P)"
    using degree by (cases "weighted_degree rho sigma (pbw_symbol P)") (auto simp: v_degree_def)
  have nz: "leading_form rho sigma P\<noteq>0"
    unfolding leading_form_def by (rule weighted_top_component_nonzero[OF pd])
  have homogeneous:
    "weighted_homogeneous rho sigma (v_degree rho sigma P) (leading_form rho sigma P)"
    unfolding leading_form_def by (rule weighted_component_homogeneous)
  have nonzero: "v_degree rho sigma P\<noteq>0" using degree by arith
  obtain R where R: "R\<in>weyl_algebra" "R\<in>op_adjoin {P,Q}"
    "biv_poisson (leading_form rho sigma P) (leading_form rho sigma R)\<noteq>0"
    using generated_nonzero_leading_bracket_exists[OF P Q exact homogeneous nz nonzero] by blast
  show ?thesis
    by (rule joseph_two_bracket_of_generated_nonzero_bracket[OF P Q R(1) exact weight R(2,3)])
qed

end
