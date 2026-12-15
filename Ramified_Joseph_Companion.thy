theory Ramified_Joseph_Companion
  imports Ramified_First_Face_Poisson Finite_Cut_Transport Bivariate_Multiplicity_Ratios
begin

text \<open>Ramified commutator top faces, finite-cut dimension witnesses, ramified Joseph
two-brackets, scalar fixed points, and finite-cut companions.\<close>

section \<open>Ramified Commutator Top Face\<close>

lemma ramified_face_bracket_coeff_weight_lattice:
  assumes nonzero: "coeff (ramified_face_bracket l rho sigma P Q) j\<noteq>0"
  shows "rho dvd ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-
    int l*(rho+sigma)-int l*sigma*int j"
proof -
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma Q"
  let ?A = "ramified_weight_deg l rho sigma P"
  let ?D = "ramified_weight_deg l rho sigma Q"
  let ?den = "of_nat l*of_int rho::complex"
  let ?H = "[:of_int ?D/?den:]*(pderiv ?f*?g)-[:of_int ?A/?den:]*(?f*pderiv ?g)"
  have nonzero: "coeff ?H j\<noteq>0" using nonzero by (simp only: ramified_face_bracket_def; simp)
    let ?F = "\<lambda>n m. if n+m=j+1 then (of_int ?D/?den*of_nat n-of_int ?A/?den*of_nat m)*coeff ?f n*coeff ?g m else 0"
    have sum_nonzero: "(\<Sum>n\<in>polynomial_support ?f. \<Sum>m\<in>polynomial_support ?g. ?F n m)\<noteq>0"
      using nonzero by (simp only: polynomial_derivative_bracket_coeff_support_pairs; simp)
    obtain n where n: "n\<in>polynomial_support ?f"
      and inner: "(\<Sum>m\<in>polynomial_support ?g. ?F n m)\<noteq>0"
      using sum_nonzero by (rule sum.not_neutral_contains_not_neutral)
    obtain m where m: "m\<in>polynomial_support ?g" and term_nonzero: "?F n m\<noteq>0"
      using inner by (rule sum.not_neutral_contains_not_neutral)
    have first: "n+m=j+1" using term_nonzero by (cases "n+m=j+1") auto
    let ?B = "ramified_pbw_top_laurent l P n"
    let ?C = "ramified_pbw_top_laurent l Q m"
    let ?v = "?B+?C-int l"
    have topP: "rho*?B+int l*sigma*int n=?A"
      using n by (simp add: ramified_top_face_polynomial_mem_support_iff)
    have topQ: "rho*?C+int l*sigma*int m=?D"
      using m by (simp add: ramified_top_face_polynomial_mem_support_iff)
    have cast: "int n+int m=int j+1" using first by presburger
    have castmul: "int l*sigma*(int n+int m)=int l*sigma*(int j+1)" by (simp only: cast)
    have weight: "ramified_weight l rho sigma (?v,j)=?A+?D-int l*(rho+sigma)"
      using topP topQ castmul unfolding ramified_weight_def by (simp add: algebra_simps; arith)

  have numerator: "?A+?D-int l*(rho+sigma)-int l*sigma*int j=rho*?v"
    using weight by (simp add: ramified_weight_def)
  show ?thesis by (simp only: numerator) simp
qed

lemma ramified_first_weight_component_eq_bracket:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
  shows "ramified_weight_component_polynomial l rho sigma
    (ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma))
    (laurent_comp P Q-laurent_comp Q P)=ramified_face_bracket l rho sigma P Q"
proof (rule poly_eqI)
  fix j
  let ?b = "ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
  let ?num = "?b-int l*sigma*int j"
  show "coeff (ramified_weight_component_polynomial l rho sigma ?b (laurent_comp P Q-laurent_comp Q P)) j=
    coeff (ramified_face_bracket l rho sigma P Q) j"
  proof (cases "rho dvd ?num")
    case True
    have cancel: "rho*(?num div rho)=?num" by (rule dvd_mult_div_cancel[OF True])
    have weight: "ramified_weight l rho sigma (?num div rho,j)=?b"
      using cancel by (simp only: ramified_weight_def fst_conv snd_conv; arith)
    have coeff: "ramified_pbw_coeff l (laurent_comp P Q-laurent_comp Q P) (?num div rho) j=
      coeff (ramified_face_bracket l rho sigma P Q) j"
      using ramified_commutator_first_face_polynomial_bracket[OF l rho positive P Q Pnz Qnz weight]
      by (simp only: ramified_pbw_coeff_def ramified_face_bracket_def)
    show ?thesis by (simp only: ramified_weight_component_coeff True if_True coeff)
  next
    case False
    have zero: "coeff (ramified_face_bracket l rho sigma P Q) j=0"
      using False
        ramified_face_bracket_coeff_weight_lattice[where l=l and rho=rho and sigma=sigma and P=P and Q=Q and j=j]
        by blast
    show ?thesis by (simp only: ramified_weight_component_coeff False if_False zero)
  qed
qed

lemma ramified_noncentralizing_commutator_top_face:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and Qnz: "Q\<noteq>0"
    and bracket: "ramified_face_bracket l rho sigma P Q\<noteq>0"
  shows "ramified_top_face_polynomial l rho sigma (laurent_comp P Q-laurent_comp Q P)=
    ramified_face_bracket l rho sigma P Q"
proof -
  have carrier: "laurent_comp P Q-laurent_comp Q P\<in>ramified_operator_algebra l"
    by (intro ramified_algebra_diff ramified_algebra_comp P Q)
  have degree: "ramified_weight_deg l rho sigma (laurent_comp P Q-laurent_comp Q P)=
    ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma Q-int l*(rho+sigma)"
    by (rule ramified_noncentralizing_commutator_weight[OF l rho positive P Q Pnz Qnz bracket])
  have component: "ramified_weight_component_polynomial l rho sigma
    (ramified_weight_deg l rho sigma (laurent_comp P Q-laurent_comp Q P))
    (laurent_comp P Q-laurent_comp Q P)=ramified_top_face_polynomial l rho sigma (laurent_comp P Q-laurent_comp Q P)"
    by (rule ramified_weight_component_at_degree[OF l rho carrier])
  show ?thesis
    using component ramified_first_weight_component_eq_bracket[OF l rho positive P Q Pnz Qnz]
    by (simp only: degree)
qed

lemma ramified_face_bracket_eq_neg_centralization:
  "ramified_face_bracket l rho sigma P Q= -ramified_face_centralization l rho sigma P Q"
  by (simp add: ramified_face_bracket_def ramified_face_centralization_def algebra_simps)

lemma ramified_face_centralization_zero_right:
  assumes l: "0<l"
  shows "ramified_face_centralization l rho sigma P 0=0"
  by (simp add: ramified_face_centralization_def ramified_top_face_polynomial_zero[OF l])

section \<open>Polynomial Finite Cut Dimension Witness\<close>

lemma finite_cut_quadratic_word_rank_exceeds_interval:
  "2*(2*(4*C+2)*C)+1<(4*C+2)*(4*C+2)" for C :: nat
proof -
  have equal: "(4*C+2)*(4*C+2)=2*(2*(4*C+2)*C)+1+(8*C+3)"
    by (simp add: algebra_simps)
  show ?thesis using equal by arith
qed

lemma finite_cut_generated_noncentralizing_face_exists:
  fixes P Q :: "complex poly_operator"
  assumes l: "0<l" and P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id"
    and history: "admissible_ramified_history l cuts" and rho: "0<rho"
    and U: "U\<in>ramified_operator_algebra l" and Unz: "U\<noteq>0"
    and degree: "ramified_weight_deg l rho sigma U\<noteq>0"
  shows "\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
    ramified_face_centralization l rho sigma U (finite_cut_image l cuts R)\<noteq>0"
proof (rule ccontr)
  assume no: "\<not>(\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
    ramified_face_centralization l rho sigma U (finite_cut_image l cuts R)\<noteq>0)"
  have central_source: "ramified_face_centralization l rho sigma U (finite_cut_image l cuts R)=0"
    if "R\<in>weyl_algebra" "R\<in>op_adjoin {P,Q}" for R using no that by blast
  obtain D where pbound: "\<forall>e\<in>biv_support (pbw_symbol P). fst e\<le>D \<and> snd e\<le>D"
    and qbound: "\<forall>e\<in>biv_support (pbw_symbol Q). fst e\<le>D \<and> snd e\<le>D"
    using pair_symbol_coordinate_bound_exists[of P Q] by blast
  have hP: "\<And>e. e\<in>biv_support (pbw_symbol P) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D" using pbound by blast
  have hQ: "\<And>e. e\<in>biv_support (pbw_symbol Q) \<Longrightarrow> fst e\<le>D \<and> snd e\<le>D" using qbound by blast
  let ?C = "l*((length cuts+1)*nat(abs rho)+nat(abs sigma))*D"
  let ?N = "4*?C+2"
  let ?B = "2*?N*?C"
  let ?S = "ramified_operator_vector.span (rectangular_finite_cut_words l cuts P Q ?N ?N)"
  have scalar_bound: "int l*((int(length cuts)+1)*abs rho+abs sigma)*int ((?N+?N)*D)=int ?B"
    by (simp add: algebra_simps)
  have span_bound: "T\<in>ramified_operator_algebra l \<and>
    (\<forall>p\<in>ramified_pbw_support l T. abs(ramified_weight l rho sigma p)\<le>int ?B)"
    if member: "T\<in>?S" for T
  proof -
    have raw: "T\<in>ramified_operator_algebra l \<and>
      (\<forall>p\<in>ramified_pbw_support l T. abs(ramified_weight l rho sigma p)\<le>
        int l*((int(length cuts)+1)*abs rho+abs sigma)*int ((?N+?N)*D))"
    proof (rule rectangular_finite_cut_word_span_signed_bound[where l=l and P=P and Q=Q and D=D
      and N="?N" and M="?N" and rho=rho and sigma=sigma and cuts=cuts and T=T, OF l P Q])
      fix e assume e: "e\<in>biv_support(pbw_symbol P)"
      show "fst e\<le>D \<and> snd e\<le>D" by (rule hP[OF e])
    next
      fix e assume e: "e\<in>biv_support(pbw_symbol Q)"
      show "fst e\<le>D \<and> snd e\<le>D" by (rule hQ[OF e])
    next
      show "admissible_ramified_history l cuts" by (rule history)
    next
      show "T\<in>ramified_operator_vector.span(rectangular_finite_cut_words l cuts P Q ?N ?N)"
        by (rule member)
    qed
    show ?thesis
    proof (rule conjI)
      show "T\<in>ramified_operator_algebra l" by (rule conjunct1[OF raw])
      show "\<forall>p\<in>ramified_pbw_support l T. abs(ramified_weight l rho sigma p)\<le>int ?B"
      proof (intro ballI)
        fix p assume p: "p\<in>ramified_pbw_support l T"
        have bound: "abs(ramified_weight l rho sigma p)\<le>
          int l*((int(length cuts)+1)*abs rho+abs sigma)*int ((?N+?N)*D)"
          by (rule bspec[OF conjunct2[OF raw] p])
        show "abs(ramified_weight l rho sigma p)\<le>int ?B"
          by (subst scalar_bound[symmetric]; rule bound)
      qed
    qed
  qed
  have carrier: "?S\<subseteq>ramified_operator_algebra l" using span_bound by blast
  have central: "ramified_face_centralization l rho sigma U T=0" if member: "T\<in>?S" for T
  proof -
    obtain R where R: "R\<in>weyl_algebra" "R\<in>op_adjoin {P,Q}" "finite_cut_image l cuts R=T"
      using rectangular_finite_cut_word_span_recovery[OF l P Q member] by blast
    show ?thesis using central_source[OF R(1,2)] by (simp only: R(3))
  qed
  have lower: "ramified_pbw_coeff l T i j=0"
    if member: "T\<in>?S" and below: "ramified_weight l rho sigma (i,j)< -int ?B" for T i j
  proof (rule ccontr)
    assume nonzero: "ramified_pbw_coeff l T i j\<noteq>0"
    have Tc: "T\<in>ramified_operator_algebra l" using carrier member by blast
    have support: "(i,j)\<in>ramified_pbw_support l T"
      using nonzero ramified_pbw_support_mem_iff[OF l Tc] by blast
    have bound: "abs(ramified_weight l rho sigma (i,j))\<le>int ?B"
      using span_bound[OF member] support by blast
    show False using bound below by arith
  qed
  have upper: "ramified_pbw_coeff l T i j=0"
    if member: "T\<in>?S" and above: "-int ?B+int(2*?B+1)\<le>ramified_weight l rho sigma (i,j)" for T i j
  proof (rule ccontr)
    assume nonzero: "ramified_pbw_coeff l T i j\<noteq>0"
    have Tc: "T\<in>ramified_operator_algebra l" using carrier member by blast
    have support: "(i,j)\<in>ramified_pbw_support l T"
      using nonzero ramified_pbw_support_mem_iff[OF l Tc] by blast
    have bound: "abs(ramified_weight l rho sigma (i,j))\<le>int ?B"
      using span_bound[OF member] support by blast
    show False using bound above by (simp add: algebra_simps; arith)
  qed
  have rank_upper: "ramified_operator_vector.dim ?S\<le>2*?B+1"
    by (rule ramified_top_centralizer_finrank_le_interval[OF l rho ramified_operator_vector.subspace_span carrier U Unz degree lower upper central])
  have rank_lower: "ramified_operator_vector.dim ?S=?N*?N"
    by (rule exact_pair_rectangular_finite_cut_words_finrank[OF l P Q exact])
  show False
    using rank_upper rank_lower finite_cut_quadratic_word_rank_exceeds_interval[of ?C] by arith
qed

section \<open>Ramified Joseph Two Bracket\<close>

lemma ramifiedJosephChain_carrier:
  assumes P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
  shows "ramifiedJosephChain P R n\<in>ramified_operator_algebra l"
proof (induction n)
  case 0 show ?case by (simp only: ramifiedJosephChain.simps; rule R)
next
  case (Suc n)
  have carrier:
    "laurent_comp P (ramifiedJosephChain P R n)-laurent_comp (ramifiedJosephChain P R n) P\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_diff[OF ramified_algebra_comp[OF P Suc.IH] ramified_algebra_comp[OF Suc.IH P]])
  show ?case by (simp only: ramifiedJosephChain.simps; rule carrier)
qed

definition RamifiedJosephTwoBracketAt where
  "RamifiedJosephTwoBracketAt l rho sigma P R n \<longleftrightarrow>
    ramified_face_centralization l rho sigma P (ramifiedJosephChain P R n)\<noteq>0 \<and>
    ramifiedJosephChain P R (Suc n)\<noteq>0 \<and>
    ramified_top_face_polynomial l rho sigma (ramifiedJosephChain P R (Suc n))=
      -ramified_face_centralization l rho sigma P (ramifiedJosephChain P R n) \<and>
    ramified_weight_deg l rho sigma (ramifiedJosephChain P R (Suc n))=
      ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma (ramifiedJosephChain P R n)-int l*(rho+sigma) \<and>
    ramified_face_centralization l rho sigma P (ramifiedJosephChain P R (Suc n))=0"

lemma ramified_two_bracket_of_terminating_chain:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and first: "ramified_face_centralization l rho sigma P R\<noteq>0"
    and terminal: "\<exists>n. ramifiedJosephChain P R n=0"
  shows "\<exists>n. RamifiedJosephTwoBracketAt l rho sigma P R n"
proof -
  let ?B = "\<lambda>n. ramified_face_centralization l rho sigma P (ramifiedJosephChain P R n)"
  obtain terminal_n where killed: "ramifiedJosephChain P R terminal_n=0" using terminal by blast
  have zero: "?B terminal_n=0" by (simp only: killed ramified_face_centralization_zero_right[OF l])
  have exists: "\<exists>n. ?B n=0" by (rule exI[of _ terminal_n]) (rule zero)
  let ?N = "LEAST n. ?B n=0"
  have N: "?B ?N=0" by (rule LeastI_ex[OF exists])
  have Npos: "0<?N" using N first by (cases ?N) auto
  have prev: "?B (?N-1)\<noteq>0"
  proof
    assume zero: "?B (?N-1)=0"
    have "?N\<le>?N-1" by (rule Least_le[where P="\<lambda>n. ?B n=0" and k="?N-1"]) (rule zero)
    then show False using Npos by arith
  qed
  let ?T = "ramifiedJosephChain P R (?N-1)"
  have T: "?T\<in>ramified_operator_algebra l" by (rule ramifiedJosephChain_carrier[OF P R])
  have Tnz: "?T\<noteq>0"
  proof
    assume zeroT: "?T=0"
    have zeroB: "?B (?N-1)=0"
      by (subst zeroT; rule ramified_face_centralization_zero_right[OF l])
    show False using prev zeroB by contradiction
  qed
  have bracket: "ramified_face_bracket l rho sigma P ?T\<noteq>0"
    by (simp only: ramified_face_bracket_eq_neg_centralization) (use prev in simp)
  have successor: "ramifiedJosephChain P R ?N=laurent_comp P ?T-laurent_comp ?T P"
  proof -
    have index: "?N=Suc(?N-1)" using Npos by arith
    show ?thesis by (subst (1) index) (rule ramifiedJosephChain.simps)
  qed
  have face: "ramified_top_face_polynomial l rho sigma (ramifiedJosephChain P R ?N)=-?B (?N-1)"
    by (simp only: successor
        ramified_noncentralizing_commutator_top_face[OF l rho positive P T Pnz Tnz bracket]
      ramified_face_bracket_eq_neg_centralization)
  have degree: "ramified_weight_deg l rho sigma (ramifiedJosephChain P R ?N)=
    ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma ?T-int l*(rho+sigma)"
    by (simp only: successor
        ramified_noncentralizing_commutator_weight[OF l rho positive P T Pnz Tnz bracket])
  have nextnz: "ramifiedJosephChain P R ?N\<noteq>0"
  proof
    assume killed: "ramifiedJosephChain P R ?N=0"
    have "?B (?N-1)=0" using face
      by (simp only: killed ramified_top_face_polynomial_zero[OF l]) simp
    then show False using prev by contradiction
  qed
  have index: "Suc(?N-1)=?N" using Npos by arith
  show ?thesis by (intro exI[of _ "?N-1"])
    (simp only: RamifiedJosephTwoBracketAt_def index; intro conjI prev nextnz face degree N)
qed

lemma finite_cut_generated_two_bracket_exists:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id" and history: "admissible_ramified_history l cuts"
    and rho: "0<rho" and positive: "0<rho+sigma"
    and Unz: "finite_cut_image l cuts P\<noteq>0"
    and degree: "ramified_weight_deg l rho sigma (finite_cut_image l cuts P)\<noteq>0"
  shows "\<exists>R. R\<in>weyl_algebra \<and> R\<in>op_adjoin {P,Q} \<and>
    (\<exists>n. RamifiedJosephTwoBracketAt l rho sigma (finite_cut_image l cuts P) (finite_cut_image l cuts R) n)"
proof -
  obtain R where R: "R\<in>weyl_algebra" "R\<in>op_adjoin {P,Q}"
    "ramified_face_centralization l rho sigma (finite_cut_image l cuts P) (finite_cut_image l cuts R)\<noteq>0"
    using finite_cut_generated_noncentralizing_face_exists[OF l P Q exact history rho finite_cut_image_carrier[OF l] Unz degree]
      by blast
  have terminal:
    "\<exists>n. ramifiedJosephChain (finite_cut_image l cuts P) (finite_cut_image l cuts R) n=0"
    by (rule ramified_generated_chain_terminates_of_finite_cut_map[OF l P Q exact R(2)])
  have witness:
    "\<exists>n. RamifiedJosephTwoBracketAt l rho sigma (finite_cut_image l cuts P) (finite_cut_image l cuts R) n"
    by (rule ramified_two_bracket_of_terminating_chain[OF l rho positive finite_cut_image_carrier[OF l]
      finite_cut_image_carrier[OF l] Unz R(3) terminal])
  show ?thesis by (intro exI[of _ R] conjI R(1,2) witness)
qed

section \<open>Ramified Two Bracket Scalar Fixed Point\<close>

lemma ramifiedFaceCentralization_clear_denominator:
  assumes l: "0<l" and rho: "0<rho"
  shows "[:of_nat l*of_int rho:]*ramified_face_centralization l rho sigma P R=
    [:of_int (ramified_weight_deg l rho sigma P):]*ramified_top_face_polynomial l rho sigma P*
      pderiv (ramified_top_face_polynomial l rho sigma R)-
    [:of_int (ramified_weight_deg l rho sigma R):]*pderiv (ramified_top_face_polynomial l rho sigma P)*
      ramified_top_face_polynomial l rho sigma R"
proof -
  let ?d = "of_nat l*of_int rho::complex"
  have lne: "l\<noteq>0" using l by arith
  have rhone: "rho\<noteq>0" using rho by arith
  have dne: "?d\<noteq>0" using l rho by simp
  have clear: "([:?d:]*[:a/?d:]::complex poly)=[:a:]" for a
    by (rule poly_eqI) (simp add: lne rhone)
  show ?thesis by (simp only: ramified_face_centralization_def right_diff_distrib)
    (simp only: mult.assoc[symmetric] clear)
qed

lemma ramified_two_bracket_scalar_fixed_point:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and degree: "0<ramified_weight_deg l rho sigma P"
    and witness: "RamifiedJosephTwoBracketAt l rho sigma P R n"
  shows "\<exists>q. ramified_top_face_polynomial l rho sigma (ramifiedJosephChain P R (Suc n))*q=
    ramified_top_face_polynomial l rho sigma P*ramified_top_face_polynomial l rho sigma (ramifiedJosephChain P R n) \<and>
    [:of_int (ramified_weight_deg l rho sigma P):]*ramified_top_face_polynomial l rho sigma P*pderiv q-
      [:of_int (int l*(rho+sigma)):]*pderiv (ramified_top_face_polynomial l rho sigma P)*q=
      -[:of_nat l*of_int rho:]*ramified_top_face_polynomial l rho sigma P"
proof -
  let ?T = "ramifiedJosephChain P R n"
  let ?H = "ramifiedJosephChain P R (Suc n)"
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma ?T"
  let ?h = "ramified_top_face_polynomial l rho sigma ?H"
  let ?m = "ramified_weight_deg l rho sigma P"
  let ?a = "ramified_weight_deg l rho sigma ?T"
  let ?r = "ramified_weight_deg l rho sigma ?H"
  let ?d = "of_nat l*of_int rho::complex"
  have first: "ramified_face_centralization l rho sigma P ?T\<noteq>0"
    and Hnz: "?H\<noteq>0" and face: "?h= -ramified_face_centralization l rho sigma P ?T"
    and weight: "?r=?m+?a-int l*(rho+sigma)"
    and second: "ramified_face_centralization l rho sigma P ?H=0"
    using witness unfolding RamifiedJosephTwoBracketAt_def by blast+
  have Tnz: "?T\<noteq>0"
  proof
    assume zero: "?T=0"
    have "ramified_face_centralization l rho sigma P ?T=0"
      by (simp only: zero ramified_face_centralization_zero_right[OF l])
    then show False using first by contradiction
  qed
  have Tc: "?T\<in>ramified_operator_algebra l" and Hc: "?H\<in>ramified_operator_algebra l"
    by (rule ramifiedJosephChain_carrier[OF P R])+
  have f: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
  have g: "?g\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l Tc rho Tnz])
  have h: "?h\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l Hc rho Hnz])
  have central: "ramified_face_centralization l rho sigma P ?T= -?h" using face by simp
  have firstEq: "[:of_int ?m:]*?f*pderiv ?g-[:of_int ?a:]*?g*pderiv ?f=(-[:?d:])*?h"
  proof -
    have clear: "[:?d:]*ramified_face_centralization l rho sigma P ?T=
      [:of_int ?m:]*?f*pderiv ?g-[:of_int ?a:]*pderiv ?f*?g"
      by (rule ramifiedFaceCentralization_clear_denominator[OF l rho])
    show ?thesis using clear by (simp only: central; simp add: mult.commute mult.assoc)
  qed
  have secondEq: "[:of_int ?m:]*?f*pderiv ?h-[:of_int ?r:]*pderiv ?f*?h=0"
    using ramifiedFaceCentralization_clear_denominator[OF l rho, where P=P and R="?H" and sigma=sigma]
    by (simp only: second mult_zero_right)
  have delta: "0<int l*(rho+sigma)" using l positive by simp
  show ?thesis
    by (rule polynomial_two_bracket_fixed_point_exists[OF f g h degree delta weight firstEq secondEq])
qed

lemma ramifiedTopFacePolynomial_weight_lattice:
  "PolynomialWeightLattice rho (int l*sigma) (ramified_weight_deg l rho sigma P) (ramified_top_face_polynomial l rho sigma P)"
proof (unfold PolynomialWeightLattice_def, intro allI impI)
  fix j assume nonzero: "coeff (ramified_top_face_polynomial l rho sigma P) j\<noteq>0"
  have support: "j\<in>polynomial_support (ramified_top_face_polynomial l rho sigma P)"
    using nonzero by (simp only: polynomial_support_def mem_Collect_eq; simp)
  have weight:
    "rho*ramified_pbw_top_laurent l P j+int l*sigma*int j=ramified_weight_deg l rho sigma P"
    using support by (simp only: ramified_top_face_polynomial_mem_support_iff)
  have num: "ramified_weight_deg l rho sigma P-int l*sigma*int j=rho*ramified_pbw_top_laurent l P j"
    using weight by arith
  show "rho dvd ramified_weight_deg l rho sigma P-int l*sigma*int j" by (simp only: num) simp
qed

lemma ramified_two_bracket_scalar_fixed_point_with_lattice:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and degree: "0<ramified_weight_deg l rho sigma P"
    and witness: "RamifiedJosephTwoBracketAt l rho sigma P R n"
  shows "\<exists>q. PolynomialWeightLattice rho (int l*sigma) (int l*(rho+sigma)) q \<and>
    ramified_top_face_polynomial l rho sigma (ramifiedJosephChain P R (Suc n))*q=
      ramified_top_face_polynomial l rho sigma P*ramified_top_face_polynomial l rho sigma (ramifiedJosephChain P R n) \<and>
    [:of_int (ramified_weight_deg l rho sigma P):]*ramified_top_face_polynomial l rho sigma P*pderiv q-
      [:of_int (int l*(rho+sigma)):]*pderiv (ramified_top_face_polynomial l rho sigma P)*q=
      -[:of_nat l*of_int rho:]*ramified_top_face_polynomial l rho sigma P"
proof -
  let ?T = "ramifiedJosephChain P R n"
  let ?H = "ramifiedJosephChain P R (Suc n)"
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?g = "ramified_top_face_polynomial l rho sigma ?T"
  let ?h = "ramified_top_face_polynomial l rho sigma ?H"
  obtain q where division: "?h*q=?f*?g" and fixed:
    "[:of_int (ramified_weight_deg l rho sigma P):]*?f*pderiv q-
      [:of_int (int l*(rho+sigma)):]*pderiv ?f*q= -[:of_nat l*of_int rho:]*?f"
    using ramified_two_bracket_scalar_fixed_point[OF l rho positive P R Pnz degree witness] by blast
  have Hnz: "?H\<noteq>0" and weight: "ramified_weight_deg l rho sigma ?H=
    ramified_weight_deg l rho sigma P+ramified_weight_deg l rho sigma ?T-int l*(rho+sigma)"
    using witness unfolding RamifiedJosephTwoBracketAt_def by blast+
  have Hc: "?H\<in>ramified_operator_algebra l" by (rule ramifiedJosephChain_carrier[OF P R])
  have h: "?h\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l Hc rho Hnz])
  have cast: "int(nat rho)=rho" using rho by simp
  have rhonat: "0<nat rho" using rho by simp
  have fL:
    "PolynomialWeightLattice (int(nat rho)) (int l*sigma) (ramified_weight_deg l rho sigma P) ?f"
    by (simp only: cast; rule ramifiedTopFacePolynomial_weight_lattice)
  have gL:
    "PolynomialWeightLattice (int(nat rho)) (int l*sigma) (ramified_weight_deg l rho sigma ?T) ?g"
    by (simp only: cast; rule ramifiedTopFacePolynomial_weight_lattice)
  have hL:
    "PolynomialWeightLattice (int(nat rho)) (int l*sigma) (ramified_weight_deg l rho sigma ?H) ?h"
    by (simp only: cast; rule ramifiedTopFacePolynomial_weight_lattice)
  have native_lattice: "PolynomialWeightLattice (int(nat rho)) (int l*sigma) (int l*(rho+sigma)) q"
    by (rule polynomial_quotient_weight_lattice[OF rhonat h fL gL hL weight division])
  have lattice: "PolynomialWeightLattice rho (int l*sigma) (int l*(rho+sigma)) q"
    by (subst cast[symmetric]; rule native_lattice)
  show ?thesis by (intro exI[of _ q] conjI lattice division fixed)
qed

section \<open>Polynomial Finite Cut Companion\<close>

lemma ramified_scalar_fixed_point_realizes_homogeneous_companion:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and Pnz: "P\<noteq>0"
    and lattice: "PolynomialWeightLattice rho (int l*sigma) (int l*(rho+sigma)) q"
    and fixed: "[:of_int (ramified_weight_deg l rho sigma P):]*ramified_top_face_polynomial l rho sigma P*pderiv q-
      [:of_int (int l*(rho+sigma)):]*pderiv (ramified_top_face_polynomial l rho sigma P)*q=
      -[:of_nat l*of_int rho:]*ramified_top_face_polynomial l rho sigma P"
  shows "\<exists>F\<in>ramified_operator_algebra l. F\<noteq>0 \<and>
    (\<forall>p\<in>ramified_pbw_support l F. ramified_weight l rho sigma p=int l*(rho+sigma)) \<and>
    ramified_weight_deg l rho sigma F=int l*(rho+sigma) \<and>
    ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P \<and>
    ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
proof -
  let ?f = "ramified_top_face_polynomial l rho sigma P"
  let ?d = "of_nat l*of_int rho::complex"
  let ?b = "int l*(rho+sigma)"
  have f: "?f\<noteq>0" by (rule ramified_top_face_polynomial_ne_zero[OF l P rho Pnz])
  have dne: "?d\<noteq>0" using l rho by simp
  have constant_nz: "([:?d:]::complex poly)\<noteq>0" using dne by simp
  have q: "q\<noteq>0"
  proof
    assume zero: "q=0"
    have impossible: "(0::complex poly)= -[:?d:]*?f" using fixed
      by (simp only: zero pderiv_0 mult_zero_right diff_self)
    show False using impossible constant_nz f by simp
  qed
  let ?F = "ramifiedPolynomialFace l rho sigma ?b q"
  have Fc: "?F\<in>ramified_operator_algebra l" by (rule ramifiedPolynomialFace_carrier)
  have Fnz: "?F\<noteq>0" by (rule ramifiedPolynomialFace_ne_zero[OF l q lattice])
  have degree: "ramified_weight_deg l rho sigma ?F=?b"
    by (rule ramifiedPolynomialFace_weight[OF l q lattice])
  have top: "ramified_top_face_polynomial l rho sigma ?F=q"
    by (rule ramifiedPolynomialFace_top_face[OF l rho q lattice])
  have cleared: "[:?d:]*ramified_face_centralization l rho sigma P ?F=[:?d:]*(-?f)"
    using ramifiedFaceCentralization_clear_denominator[OF l rho, where P=P and R="?F" and sigma=sigma] fixed
    by (simp only: degree top mult_minus_right minus_mult_left)
  have central: "ramified_face_centralization l rho sigma P ?F= -?f"
    using cleared by (simp only: mult_left_cancel[OF constant_nz])
  have bracket: "ramified_face_bracket l rho sigma P ?F=?f"
    by (simp only: ramified_face_bracket_eq_neg_centralization central minus_minus)
  have bracketnz: "ramified_face_bracket l rho sigma P ?F\<noteq>0" by (subst bracket; rule f)
  have commdegree:
    "ramified_weight_deg l rho sigma (laurent_comp P ?F-laurent_comp ?F P)=ramified_weight_deg l rho sigma P"
    using ramified_noncentralizing_commutator_weight[OF l rho positive P Fc Pnz Fnz bracketnz]
      by (simp only: degree add_diff_cancel_right')
  have commface: "ramified_top_face_polynomial l rho sigma (laurent_comp P ?F-laurent_comp ?F P)=?f"
    by (simp only: ramified_noncentralizing_commutator_top_face[OF l rho positive P Fc Pnz Fnz bracketnz] bracket)
  have support: "\<forall>p\<in>ramified_pbw_support l ?F. ramified_weight l rho sigma p=?b"
    using ramifiedPolynomialFace_support_weight[OF l lattice] by blast
  show ?thesis by (intro bexI[of _ "?F"] Fc conjI Fnz support degree commdegree commface)
qed

lemma ramified_two_bracket_homogeneous_companion_exists:
  assumes l: "0<l" and rho: "0<rho" and positive: "0<rho+sigma"
    and P: "P\<in>ramified_operator_algebra l" and R: "R\<in>ramified_operator_algebra l"
    and Pnz: "P\<noteq>0" and degree: "0<ramified_weight_deg l rho sigma P"
    and witness: "RamifiedJosephTwoBracketAt l rho sigma P R n"
  shows "\<exists>F\<in>ramified_operator_algebra l. F\<noteq>0 \<and>
    (\<forall>p\<in>ramified_pbw_support l F. ramified_weight l rho sigma p=int l*(rho+sigma)) \<and>
    ramified_weight_deg l rho sigma F=int l*(rho+sigma) \<and>
    ramified_weight_deg l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_weight_deg l rho sigma P \<and>
    ramified_top_face_polynomial l rho sigma (laurent_comp P F-laurent_comp F P)=ramified_top_face_polynomial l rho sigma P"
proof -
  obtain q where lattice: "PolynomialWeightLattice rho (int l*sigma) (int l*(rho+sigma)) q" and fixed:
    "[:of_int (ramified_weight_deg l rho sigma P):]*ramified_top_face_polynomial l rho sigma P*pderiv q-
      [:of_int (int l*(rho+sigma)):]*pderiv (ramified_top_face_polynomial l rho sigma P)*q=
      -[:of_nat l*of_int rho:]*ramified_top_face_polynomial l rho sigma P"
    using ramified_two_bracket_scalar_fixed_point_with_lattice[OF l rho positive P R Pnz degree witness]
      by blast
  show ?thesis
    by (rule ramified_scalar_fixed_point_realizes_homogeneous_companion[OF l rho positive P Pnz lattice fixed])
qed

lemma finite_cut_generated_homogeneous_companion_exists:
  assumes l: "0<l" and history: "admissible_ramified_history l cuts"
    and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and exact: "op_comp Q P-op_comp P Q=id" and rho: "0<rho" and positive: "0<rho+sigma"
    and Unz: "finite_cut_image l cuts P\<noteq>0"
    and degree: "0<ramified_weight_deg l rho sigma (finite_cut_image l cuts P)"
  shows "\<exists>G\<in>ramified_operator_algebra l. G\<noteq>0 \<and>
    (\<forall>p\<in>ramified_pbw_support l G. ramified_weight l rho sigma p=int l*(rho+sigma)) \<and>
    ramified_weight_deg l rho sigma G=int l*(rho+sigma) \<and>
    ramified_weight_deg l rho sigma
      (laurent_comp (finite_cut_image l cuts P) G-laurent_comp G (finite_cut_image l cuts P))=
      ramified_weight_deg l rho sigma (finite_cut_image l cuts P) \<and>
    ramified_top_face_polynomial l rho sigma
      (laurent_comp (finite_cut_image l cuts P) G-laurent_comp G (finite_cut_image l cuts P))=
      ramified_top_face_polynomial l rho sigma (finite_cut_image l cuts P)"
proof -
  have degree_ne: "ramified_weight_deg l rho sigma (finite_cut_image l cuts P)\<noteq>0"
    using degree by simp
  obtain R n where R: "R\<in>weyl_algebra" "R\<in>op_adjoin {P,Q}"
    and witness:
      "RamifiedJosephTwoBracketAt l rho sigma (finite_cut_image l cuts P) (finite_cut_image l cuts R) n"
    using finite_cut_generated_two_bracket_exists[OF l P Q exact history rho positive Unz degree_ne]
      by blast
  show ?thesis by (rule ramified_two_bracket_homogeneous_companion_exists[OF l rho positive
    finite_cut_image_carrier[OF l] finite_cut_image_carrier[OF l] Unz degree witness])
qed

end
