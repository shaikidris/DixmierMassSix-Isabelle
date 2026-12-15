theory Polynomial_Cut_Common_Geometry
  imports Ramified_Slope_Alignment Wronskian_Root_Orders Polynomial_Cut_Companion
    Polynomial_Ramified_Lift Companion_Endpoint_Geometry
begin

text \<open>Polynomial cut source endpoints, common directions and weights, horizontal corner
polynomial descent, and GGV polynomial corner exclusion.\<close>

section \<open>Polynomial Cut Source Endpoints\<close>

lemma cut_oldFace_endpoints_parallel:
 fixes wP wQ::int and M N::nat
 assumes P: "0<wP" and Q: "0<wQ" and ratio: "nat wQ*M=nat wP*N"
 shows "int M*((int l div rho)*wQ-ramified_cut_exponent l rho sigma*int N)=
 int N*((int l div rho)*wP-ramified_cut_exponent l rho sigma*int M)"
proof -
 have cast: "int(nat wQ*M)=int(nat wP*N)" by (rule arg_cong[OF ratio])
 have cross: "wQ*int M=wP*int N" using cast P Q by simp
 have scaled: "(int l div rho)*(wQ*int M)=(int l div rho)*(wP*int N)"
   by (rule arg_cong[OF cross])
 show ?thesis using scaled by (simp add: algebra_simps)
qed

lemma exactPair_maxRoot_cut_parallel_endpoints_and_orders:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and direction: "is_direction rho sigma" and rho: "0<rho" and divides: "rho dvd int l"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and Pface: "in_direction rho sigma P" and Qface: "in_direction rho sigma Q"
 and exact: "op_comp Q P-op_comp P Q=id"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "2\<le>d" and n: "2\<le>n"
 and weights: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n"
 and cop: "coprime n d"
 shows "\<exists>c M N. poly(cut_poly rho sigma P)c=0 \<and>
 M=max_root_mult(cut_poly rho sigma P) \<and>M=rootMultiplicity c(cut_poly rho sigma P) \<and>
 N=rootMultiplicity c(cut_poly rho sigma Q) \<and>2\<le>M \<and>2\<le>N \<and>
 ((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M,M)
 \<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P)) \<and>
 ((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 \<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q)) \<and>
 int M*((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N)=
 int N*((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M) \<and>
 laurent_comp(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))
 (ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))-
 laurent_comp(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))
 (ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))=id"
proof -
 let ?M="max_root_mult(cut_poly rho sigma P)"
 let ?rP="(int l div rho)*v_degree rho sigma P"
 let ?rQ="(int l div rho)*v_degree rho sigma Q"
 let ?k="ramified_cut_exponent l rho sigma"
 obtain c where rootP: "poly(cut_poly rho sigma P)c=0"
 and max: "rootMultiplicity c(cut_poly rho sigma P)=?M"
 and rootQ: "poly(cut_poly rho sigma Q)c=0"
 and ratio:
   "nat(v_degree rho sigma Q)*?M=nat(v_degree rho sigma P)*rootMultiplicity c(cut_poly rho sigma Q)"
 and pointP:
   "(?rP-?k*int ?M,?M)\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))"
 and pointQ: "(?rQ-?k*int(rootMultiplicity c(cut_poly rho sigma Q)),rootMultiplicity c(cut_poly rho sigma Q))
 \<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))"
 and cutExact: "laurent_comp(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))
 (ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))-
 laurent_comp(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))
 (ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))=id"
 using exactPair_maxRoot_cut_mate_oldFace_endpoints[OF l P Q direction rho divides Ppos Qpos Pface Qface exact threshold]
   by auto
 let ?N="rootMultiplicity c(cut_poly rho sigma Q)"
 have Pne: "cut_poly rho sigma P\<noteq>0" by (rule cutPoly_ne_zero_of_InDir[OF rho Pface])
 have Qne: "cut_poly rho sigma Q\<noteq>0" by (rule cutPoly_ne_zero_of_InDir[OF rho Qface])
 have Mpos: "0<?M" using rootP Pne max by (auto simp: rootMultiplicity_def order_root)
 have Npos: "0<?N" using rootQ Qne by (auto simp: rootMultiplicity_def order_root)
 have cast: "int(nat(v_degree rho sigma Q)*?M)=int(nat(v_degree rho sigma P)*?N)"
   by (rule arg_cong[OF ratio])
 have rootRatio: "v_degree rho sigma Q*int ?M=v_degree rho sigma P*int ?N"
   using cast Ppos Qpos by simp
 have ge: "d\<le>?M \<and>n\<le>?N"
   by (rule reduced_ratio_root_orders_ge[OF Ppos weights rootRatio cop Mpos Npos])
 have parallel: "int ?M*(?rQ-?k*int ?N)=int ?N*(?rP-?k*int ?M)"
   by (rule cut_oldFace_endpoints_parallel[OF Ppos Qpos ratio])
 have Mroot: "?M=rootMultiplicity c(cut_poly rho sigma P)" by (rule sym[OF max])
 have Mge: "2\<le>?M" using ge d by arith
 have Nge: "2\<le>?N" using ge n by arith
 show ?thesis
   by (rule exI[where x=c], rule exI[where x="?M"], rule exI[where x="?N"], intro conjI)
      (rule rootP refl Mroot Mge Nge pointP pointQ parallel cutExact)+
qed

section \<open>Polynomial Cut Common Direction\<close>

lemma polynomial_cut_old_face_data:
 fixes c::complex
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
 and rho: "0<rho" and divides: "rho dvd int l" and positive: "0<rho+sigma"
 and face: "in_direction rho sigma P"
 defines "r\<equiv>(int l div rho)*v_degree rho sigma P"
 and "k\<equiv>ramified_cut_exponent l rho sigma"
 and "M\<equiv>rootMultiplicity c(cut_poly rho sigma P)"
 and "U\<equiv>ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P)"
 shows "U\<in>ramified_operator_algebra l \<and>
 (r-k*int M,M)\<in>ramified_pbw_support l U \<and>
 ramified_weight l rho sigma(r-k*int M,M)=rho*r \<and>
 (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l rho sigma p\<le>rho*r) \<and>
 (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l rho sigma p=rho*r \<longrightarrow>M\<le>snd p)"
proof -
 have nonempty: "biv_support(leading_form rho sigma P)\<noteq>{}"
   using face by (auto simp: in_direction_def)
 obtain u where u: "u\<in>biv_support(leading_form rho sigma P)" using nonempty by blast
 have pair: "(fst u,snd u)\<in>biv_support(leading_form rho sigma P)" using u by simp
 have rootStart: "((r-k*int M,M)\<in>ramified_pbw_support l U \<and>
 ramified_weight l rho sigma(r-k*int M,M)=rho*r) \<and>
 (\<forall>a j. (a,j)\<in>ramified_pbw_support l U \<longrightarrow>ramified_weight l rho sigma(a,j)=rho*r \<longrightarrow>M\<le>j)"
 using polynomialRamifiedCut_root_start_on_old_face[where c=c,
 OF l P rho divides positive pair] by (simp add: r_def k_def M_def U_def)
 have sourceBound: "\<And>a j. (a,j)\<in>ramified_pbw_support l(polynomial_ramified_lift l P) \<Longrightarrow>
 ramified_weight l rho sigma(a,j)\<le>rho*r"
   unfolding r_def by (rule polynomialRamifiedLift_weight_le_scaled_vDeg[OF l P divides])
 have cutBound: "\<And>a j. (a,j)\<in>ramified_pbw_support l U \<Longrightarrow>ramified_weight l rho sigma(a,j)\<le>rho*r"
   unfolding U_def
     by (rule ramified_cut_aut_weight_upper[OF l polynomial_ramified_lift_carrier rho divides positive sourceBound])
 have carrier: "U\<in>ramified_operator_algebra l"
   unfolding U_def by (rule ramified_cut_aut_mem[OF l polynomial_ramified_lift_carrier])
 have fullBound: "\<forall>p\<in>ramified_pbw_support l U. ramified_weight l rho sigma p\<le>rho*r"
 proof (intro ballI)
   fix p assume p: "p\<in>ramified_pbw_support l U"
   obtain a j where peq: "p=(a,j)" by (cases p) auto
   show "ramified_weight l rho sigma p\<le>rho*r" using cutBound p by (simp only: peq)
 qed
 have fullStart: "\<forall>p\<in>ramified_pbw_support l U. ramified_weight l rho sigma p=rho*r \<longrightarrow>M\<le>snd p"
 proof (intro ballI impI)
   fix p assume p: "p\<in>ramified_pbw_support l U" and w: "ramified_weight l rho sigma p=rho*r"
   obtain a j where peq: "p=(a,j)" by (cases p) auto
   show "M\<le>snd p" using rootStart p w by (auto simp: peq)
 qed
 show ?thesis using carrier rootStart fullBound fullStart by blast
qed

lemma exactPair_maxRoot_cut_exists_common_early_adjacent_face:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and direction: "is_direction rho sigma" and rho: "0<rho" and divides: "rho dvd int l"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and Pface: "in_direction rho sigma P" and Qface: "in_direction rho sigma Q"
 and exact: "op_comp Q P-op_comp P Q=id"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "2\<le>d" and n: "2\<le>n"
 and weights: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n" and cop: "coprime n d"
 and grade: "(int l div rho)*v_degree rho sigma P-(ramified_cut_exponent l rho sigma+int l)*
 int(max_root_mult(cut_poly rho sigma P))<0"
 shows "\<exists>c. poly(cut_poly rho sigma P)c=0 \<and>
 rootMultiplicity c(cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P) \<and>
 (let U=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P);
 V=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q);
 rP=(int l div rho)*v_degree rho sigma P; rQ=(int l div rho)*v_degree rho sigma Q;
 M=rootMultiplicity c(cut_poly rho sigma P); N=rootMultiplicity c(cut_poly rho sigma Q)
 in \<exists>t::rat. 0<t \<and>t<of_nat l*of_int(rho+sigma) \<and>
 (\<forall>p\<in>ramified_pbw_support l U. of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int(rho*rP)-t*of_nat M) \<and>
 (\<forall>q\<in>ramified_pbw_support l V. of_int(ramified_weight l rho sigma q)-t*of_nat(snd q)\<le>of_int(rho*rQ)-t*of_nat N) \<and>
 (\<exists>BP\<in>ramified_pbw_support l U. snd BP<M \<and>of_int(ramified_weight l rho sigma BP)-t*of_nat(snd BP)=of_int(rho*rP)-t*of_nat M) \<and>
 (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and>of_int(ramified_weight l rho sigma BQ)-t*of_nat(snd BQ)=of_int(rho*rQ)-t*of_nat N))"
proof -
 let ?rP="(int l div rho)*v_degree rho sigma P" let ?rQ="(int l div rho)*v_degree rho sigma Q"
 let ?k="ramified_cut_exponent l rho sigma"
 obtain c M N where root: "poly(cut_poly rho sigma P)c=0"
 and maximum: "M=max_root_mult(cut_poly rho sigma P)"
 and MP: "M=rootMultiplicity c(cut_poly rho sigma P)"
 and NQ: "N=rootMultiplicity c(cut_poly rho sigma Q)"
 and M2: "2\<le>M" and N2: "2\<le>N"
 and pointP:
   "(?rP-?k*int M,M)\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))"
 and pointQ:
   "(?rQ-?k*int N,N)\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))"
 and parallel: "int M*(?rQ-?k*int N)=int N*(?rP-?k*int M)"
 and cutExact: "laurent_comp(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))
 (ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))-
 laurent_comp(ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P))
 (ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q))=id"
   using exactPair_maxRoot_cut_parallel_endpoints_and_orders[OF l P Q direction rho divides Ppos Qpos Pface Qface exact threshold d n weights cop]
     by blast
 let ?U="ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P)"
 let ?V="ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q)"
 let ?E="(?rP-?k*int M,M)" let ?F="(?rQ-?k*int N,N)"
 have positive: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have Ed: "fst ?E-int l*int(snd ?E)<0" using grade maximum by (simp add: algebra_simps)
 have scale: "int M*(fst ?F-int l*int N)=int N*(fst ?E-int l*int M)"
   using parallel by (simp add: algebra_simps)
 have Mpos: "0<int M" and Npos: "0<int N" using M2 N2 by arith+
 have neg: "int N*(fst ?E-int l*int M)<0" by (rule mult_pos_neg[OF Npos]) (use Ed in simp)
 have scaled_negative: "int M*(fst ?F-int l*int N)<0" using neg by (simp only: scale)
 have Fd: "fst ?F-int l*int(snd ?F)<0"
   using scaled_negative Mpos by (simp only: snd_conv mult_less_0_iff; arith)
 note Pdata = polynomial_cut_old_face_data[where c=c,
 OF l P rho divides positive Pface]
 note Qdata = polynomial_cut_old_face_data[where c=c,
 OF l Q rho divides positive Qface]
 have Pc: "?U\<in>ramified_operator_algebra l" and Qc: "?V\<in>ramified_operator_algebra l"
 and Ew: "ramified_weight l rho sigma ?E=rho*?rP" and Fw: "ramified_weight l rho sigma ?F=rho*?rQ"
 and Pt: "\<And>p. p\<in>ramified_pbw_support l ?U \<Longrightarrow>ramified_weight l rho sigma p\<le>rho*?rP"
 and Qt: "\<And>q. q\<in>ramified_pbw_support l ?V \<Longrightarrow>ramified_weight l rho sigma q\<le>rho*?rQ"
 and Ps: "\<And>p. p\<in>ramified_pbw_support l ?U \<Longrightarrow>ramified_weight l rho sigma p=rho*?rP \<Longrightarrow>M\<le>snd p"
 and Qs: "\<And>q. q\<in>ramified_pbw_support l ?V \<Longrightarrow>ramified_weight l rho sigma q=rho*?rQ \<Longrightarrow>N\<le>snd q"
   using Pdata Qdata MP NQ by auto
 have Eorder: "2\<le>snd ?E" using M2 by (simp only: snd_conv)
 have Forder: "2\<le>snd ?F" using N2 by (simp only: snd_conv)
 have old_parallel: "int(snd ?E)*fst ?F=int(snd ?F)*fst ?E"
   using parallel by (simp only: fst_conv snd_conv)
 have Pstart: "\<And>p. p\<in>ramified_pbw_support l ?U \<Longrightarrow>
   ramified_weight l rho sigma p=rho*?rP \<Longrightarrow>snd ?E\<le>snd p"
   using Ps by (simp only: snd_conv)
 have Qstart: "\<And>q. q\<in>ramified_pbw_support l ?V \<Longrightarrow>
   ramified_weight l rho sigma q=rho*?rQ \<Longrightarrow>snd ?F\<le>snd q"
   using Qs by (simp only: snd_conv)
 note common = ramified_exact_pair_exists_common_early_adjacent_face[
   where l=l and rho=rho and sigma=sigma and P="?U" and Q="?V"
   and E="?E" and F="?F" and VP="rho*?rP" and VQ="rho*?rQ",
   OF l rho positive Pc Qc cutExact pointP pointQ Ew Fw Ed Fd
     Eorder Forder old_parallel Pt Qt Pstart Qstart]
 have selected_maximum:
   "rootMultiplicity c(cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P)"
   by (rule trans[OF MP[symmetric] maximum])
 show ?thesis
   by (rule exI[where x=c], rule conjI[OF root], rule conjI[OF selected_maximum])
      (simp only: Let_def; use common in \<open>simp only: snd_conv MP NQ\<close>)
qed

lemma exactPair_maxRoot_cut_exists_primitive_common_face:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and direction: "is_direction rho sigma" and rho: "0<rho" and divides: "rho dvd int l"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and Pface: "in_direction rho sigma P" and Qface: "in_direction rho sigma Q"
 and exact: "op_comp Q P-op_comp P Q=id"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "2\<le>d" and n: "2\<le>n"
 and weights: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n" and cop: "coprime n d"
 and grade: "(int l div rho)*v_degree rho sigma P-(ramified_cut_exponent l rho sigma+int l)*
 int(max_root_mult(cut_poly rho sigma P))<0"

 shows "\<exists>c r s. poly(cut_poly rho sigma P)c=0 \<and>
 rootMultiplicity c(cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P) \<and>
 is_direction r s \<and>0<r \<and>(sigma\<le>0 \<longrightarrow>s<0) \<and>
 (let U=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P);
 V=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q);
 M=rootMultiplicity c(cut_poly rho sigma P); N=rootMultiplicity c(cut_poly rho sigma Q);
 E=((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M,M);
 F=((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 in ramified_weight l r s E=ramified_weight_deg l r s U \<and>
 ramified_weight l r s F=ramified_weight_deg l r s V \<and>
 (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l r s p=ramified_weight_deg l r s U \<longrightarrow>
 fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)) \<and>
 (\<forall>q\<in>ramified_pbw_support l V. ramified_weight l r s q=ramified_weight_deg l r s V \<longrightarrow>
 fst F-int l*int(snd F)\<le>fst q-int l*int(snd q)) \<and>
 (\<exists>BP\<in>ramified_pbw_support l U. snd BP<M \<and>ramified_weight l r s BP=ramified_weight_deg l r s U) \<and>
 (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and>ramified_weight l r s BQ=ramified_weight_deg l r s V))"
proof -
 let ?LP="polynomial_ramified_lift l P" let ?LQ="polynomial_ramified_lift l Q"
 let ?rP="(int l div rho)*v_degree rho sigma P" let ?rQ="(int l div rho)*v_degree rho sigma Q"
 let ?k="ramified_cut_exponent l rho sigma"
 obtain c::complex and t::rat and BP BQ::"int\<times>nat" where root: "poly(cut_poly rho sigma P)c=0"
 and maximum: "rootMultiplicity c(cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P)"
 and t: "0<t" and early: "t<of_nat l*of_int(rho+sigma)"
 and Pfirst: "\<forall>p\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c ?LP).
 of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int(rho*?rP)-t*of_nat(rootMultiplicity c(cut_poly rho sigma P))"
 and Qfirst: "\<forall>q\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c ?LQ).
 of_int(ramified_weight l rho sigma q)-t*of_nat(snd q)\<le>of_int(rho*?rQ)-t*of_nat(rootMultiplicity c(cut_poly rho sigma Q))"
 and BP: "BP\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c ?LP)"
 and BQ: "BQ\<in>ramified_pbw_support l(ramified_cut_aut l rho sigma c ?LQ)"
 and Plower: "snd BP<rootMultiplicity c(cut_poly rho sigma P)"
 and Qlower: "snd BQ<rootMultiplicity c(cut_poly rho sigma Q)"
 and Ptie:
   "of_int(ramified_weight l rho sigma BP)-t*of_nat(snd BP)=of_int(rho*?rP)-t*of_nat(rootMultiplicity c(cut_poly rho sigma P))"
 and Qtie:
   "of_int(ramified_weight l rho sigma BQ)-t*of_nat(snd BQ)=of_int(rho*?rQ)-t*of_nat(rootMultiplicity c(cut_poly rho sigma Q))"
 using exactPair_maxRoot_cut_exists_common_early_adjacent_face[OF l P Q direction rho divides Ppos Qpos Pface Qface exact threshold d n weights cop grade]
 unfolding Let_def by blast
 let ?U="ramified_cut_aut l rho sigma c ?LP" let ?V="ramified_cut_aut l rho sigma c ?LQ"
 let ?M="rootMultiplicity c(cut_poly rho sigma P)" let ?N="rootMultiplicity c(cut_poly rho sigma Q)"
 let ?E="(?rP-?k*int ?M,?M)" let ?F="(?rQ-?k*int ?N,?N)"
 have positive: "0<rho+sigma" using direction by (simp add: is_direction_def)
 note Pdata = polynomial_cut_old_face_data[where c=c, OF l P rho divides positive Pface]
 note Qdata = polynomial_cut_old_face_data[where c=c, OF l Q rho divides positive Qface]
 have Pc: "?U\<in>ramified_operator_algebra l" and Qc: "?V\<in>ramified_operator_algebra l"
 and EP: "?E\<in>ramified_pbw_support l ?U" and FQ: "?F\<in>ramified_pbw_support l ?V"
 and Ew: "ramified_weight l rho sigma ?E=rho*?rP" and Fw: "ramified_weight l rho sigma ?F=rho*?rQ"
 and Pold: "\<And>p. p\<in>ramified_pbw_support l ?U \<Longrightarrow>ramified_weight l rho sigma p\<le>rho*?rP"
 and Qold: "\<And>q. q\<in>ramified_pbw_support l ?V \<Longrightarrow>ramified_weight l rho sigma q\<le>rho*?rQ"
 using Pdata Qdata by auto
 have Pf: "\<And>p. p\<in>ramified_pbw_support l ?U \<Longrightarrow>
 of_int(ramified_weight l rho sigma p)-t*of_nat(snd p)\<le>of_int(rho*?rP)-t*of_nat(snd ?E)" using Pfirst by auto
 have Qf: "\<And>q. q\<in>ramified_pbw_support l ?V \<Longrightarrow>
 of_int(ramified_weight l rho sigma q)-t*of_nat(snd q)\<le>of_int(rho*?rQ)-t*of_nat(snd ?F)" using Qfirst by auto
 have Ptie_projected: "of_int(ramified_weight l rho sigma BP)-t*of_nat(snd BP)=
   of_int(rho*?rP)-t*of_nat(snd ?E)"
   using Ptie by (simp only: snd_conv)
 have Qtie_projected: "of_int(ramified_weight l rho sigma BQ)-t*of_nat(snd BQ)=
   of_int(rho*?rQ)-t*of_nat(snd ?F)"
   using Qtie by (simp only: snd_conv)
 note primitive = ramified_common_first_tilt_primitive_face[
   where l=l and rho=rho and sigma=sigma and P="?U" and Q="?V"
   and t=t and E="?E" and F="?F" and BP=BP and BQ=BQ
   and VP="rho*?rP" and VQ="rho*?rQ",
   OF l rho Pc Qc t early EP FQ BP BQ Ew Fw Pold Qold Pf Qf
     Ptie_projected Qtie_projected]
 show ?thesis by (rule exI[where x=c])
   (simp only: Let_def; use primitive root maximum Plower Qlower BP BQ in \<open>blast\<close>)
qed

section \<open>Polynomial Cut Common Weights\<close>

lemma exactPair_maxRoot_cut_exists_common_face_positive_ratio_and_min_grade:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and direction: "is_direction rho sigma" and rho: "0<rho" and divides: "rho dvd int l"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and Pface: "in_direction rho sigma P" and Qface: "in_direction rho sigma Q"
 and exact: "op_comp Q P-op_comp P Q=id"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "2\<le>d" and n: "2\<le>n"
 and weights: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n" and cop: "coprime n d"
 and grade: "(int l div rho)*v_degree rho sigma P-(ramified_cut_exponent l rho sigma+int l)*
 int(max_root_mult(cut_poly rho sigma P))<0"


 shows "\<exists>c r s. poly(cut_poly rho sigma P)c=0 \<and>
 rootMultiplicity c(cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P) \<and>
 is_direction r s \<and>0<r \<and>(sigma\<le>0 \<longrightarrow>s<0) \<and>
 (let U=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P);
 V=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q);
 M=rootMultiplicity c(cut_poly rho sigma P); N=rootMultiplicity c(cut_poly rho sigma Q);
 E=((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M,M);
 F=((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 in ramified_weight l r s E=ramified_weight_deg l r s U \<and>
 ramified_weight l r s F=ramified_weight_deg l r s V \<and>
 0<ramified_weight_deg l r s U \<and>0<ramified_weight_deg l r s V \<and>
 ramified_weight_deg l r s V*int d=ramified_weight_deg l r s U*int n \<and>
 fst E-int l*int(snd E)<0 \<and>fst F-int l*int(snd F)<0 \<and>
 (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l r s p=ramified_weight_deg l r s U \<longrightarrow>
 fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)) \<and>
 (\<forall>q\<in>ramified_pbw_support l V. ramified_weight l r s q=ramified_weight_deg l r s V \<longrightarrow>
 fst F-int l*int(snd F)\<le>fst q-int l*int(snd q)) \<and>
 (\<exists>BP\<in>ramified_pbw_support l U. snd BP<M \<and>ramified_weight l r s BP=ramified_weight_deg l r s U) \<and>
 (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and>ramified_weight l r s BQ=ramified_weight_deg l r s V))"
proof -
 let ?LP="polynomial_ramified_lift l P" let ?LQ="polynomial_ramified_lift l Q"
 let ?U="\<lambda>c. ramified_cut_aut l rho sigma c ?LP" let ?V="\<lambda>c. ramified_cut_aut l rho sigma c ?LQ"
 let ?M="\<lambda>c. rootMultiplicity c(cut_poly rho sigma P)" let ?N="\<lambda>c. rootMultiplicity c(cut_poly rho sigma Q)"
 let ?rP="(int l div rho)*v_degree rho sigma P" let ?rQ="(int l div rho)*v_degree rho sigma Q"
 let ?k="ramified_cut_exponent l rho sigma"
 let ?E="\<lambda>c. (?rP-?k*int(?M c),?M c)" let ?F="\<lambda>c. (?rQ-?k*int(?N c),?N c)"
 obtain c r s where root: "poly(cut_poly rho sigma P)c=0" and maximum: "?M c=max_root_mult(cut_poly rho sigma P)"
 and dir: "is_direction r s" and r: "0<r" and sNeg: "sigma\<le>0 \<longrightarrow>s<0"
 and Et: "ramified_weight l r s(?E c)=ramified_weight_deg l r s(?U c)"
 and Ft: "ramified_weight l r s(?F c)=ramified_weight_deg l r s(?V c)"
 and Pmin: "\<forall>p\<in>ramified_pbw_support l(?U c). ramified_weight l r s p=ramified_weight_deg l r s(?U c) \<longrightarrow>
 fst(?E c)-int l*int(snd(?E c))\<le>fst p-int l*int(snd p)"
 and Qmin: "\<forall>q\<in>ramified_pbw_support l(?V c). ramified_weight l r s q=ramified_weight_deg l r s(?V c) \<longrightarrow>
 fst(?F c)-int l*int(snd(?F c))\<le>fst q-int l*int(snd q)"
 and BP:
   "\<exists>BP\<in>ramified_pbw_support l(?U c). snd BP<?M c \<and>ramified_weight l r s BP=ramified_weight_deg l r s(?U c)"
 and BQ:
   "\<exists>BQ\<in>ramified_pbw_support l(?V c). snd BQ<?N c \<and>ramified_weight l r s BQ=ramified_weight_deg l r s(?V c)"
   using exactPair_maxRoot_cut_exists_primitive_common_face[OF l P Q direction rho divides Ppos Qpos Pface Qface exact threshold d n weights cop grade]
   unfolding Let_def by blast
 have sumOld: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have sumNew: "0<r+s" using dir by (simp add: is_direction_def)
 have Pne: "cut_poly rho sigma P\<noteq>0" by (rule cutPoly_ne_zero_of_InDir[OF rho Pface])
 have Mpos: "0<?M c" using root Pne by (auto simp: rootMultiplicity_def order_root)
 have rootNat: "nat(v_degree rho sigma Q)*?M c=nat(v_degree rho sigma P)*?N c"
   by (rule polynomial_exact_pair_cut_root_ratio[OF l P Q rho sumOld divides Ppos Qpos exact threshold])
 have cast: "int(nat(v_degree rho sigma Q)*?M c)=int(nat(v_degree rho sigma P)*?N c)"
   by (rule arg_cong[OF rootNat])
 have rootInt: "v_degree rho sigma Q*int(?M c)=v_degree rho sigma P*int(?N c)"
   using cast Ppos Qpos by simp
 have cross: "n*?M c=d*?N c" by (rule native_reduced_root_order_cross[OF Ppos weights rootInt])
 have order: "int(snd(?E c))*int n=int(snd(?F c))*int d"
   using arg_cong[OF cross, of "\<lambda>a::nat. int a"] by (simp add: mult.commute)
 have parallel: "int(snd(?E c))*fst(?F c)=int(snd(?F c))*fst(?E c)"
   using cut_oldFace_endpoints_parallel[OF Ppos Qpos rootNat, where l=l and rho=rho and sigma=sigma]
     by simp
 have Ec: "?U c\<in>ramified_operator_algebra l" and Fc: "?V c\<in>ramified_operator_algebra l"
   by (rule ramified_cut_aut_mem[OF l polynomial_ramified_lift_carrier])+
 have cutExact: "laurent_comp(?V c)(?U c)-laurent_comp(?U c)(?V c)=id"
   by (rule ramified_cut_aut_exact_pair[OF l polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier
      polynomial_ramified_lift_bracket_one[OF l P Q exact]])
 have Epos: "0<snd(?E c)" using Mpos by simp
 have dpos: "0<d" and npos: "0<n" using d n by arith+
 have newWeights: "0<ramified_weight_deg l r s(?U c) \<and>0<ramified_weight_deg l r s(?V c) \<and>
 ramified_weight_deg l r s(?V c)*int d=ramified_weight_deg l r s(?U c)*int n"
   by (rule ramified_exact_pair_parallel_top_weights_positive_ratio[OF l r sumNew Ec Fc cutExact Epos parallel Et Ft dpos npos order])
 have Eg: "fst(?E c)-int l*int(snd(?E c))<0" using grade maximum by (simp add: algebra_simps)
 have Npos: "0<?N c"
 proof (rule ccontr)
   assume "\<not>0<?N c" then have zero: "?N c=0" by simp
   have "0<n*?M c" using npos Mpos by simp
   then show False using cross zero by simp
 qed
 have scale: "int(?M c)*(fst(?F c)-int l*int(?N c))=int(?N c)*(fst(?E c)-int l*int(?M c))"
   using parallel by (simp add: algebra_simps)
 have rhs: "int(?N c)*(fst(?E c)-int l*int(?M c))<0"
   by (rule mult_pos_neg) (use Npos Eg in simp_all)
 have left_negative: "int(?M c)*(fst(?F c)-int l*int(?N c))<0"
   using rhs by (simp only: scale)
 have multiplier_positive: "0<int(?M c)" using Mpos by simp
 have reduced_negative: "fst(?F c)-int l*int(?N c)<0"
   using left_negative multiplier_positive by (simp only: mult_less_0_iff; arith)
 have Fg: "fst(?F c)-int l*int(snd(?F c))<0"
   using reduced_negative by (simp only: snd_conv)
 show ?thesis
   by (rule exI[where x=c], rule exI[where x=r], rule exI[where x=s])
     (use root maximum dir r sNeg Et Ft newWeights Eg Fg Pmin Qmin BP BQ in \<open>auto simp: Let_def\<close>)
qed


lemma exactPair_maxRoot_cut_exists_common_face_positive_ratio:
 assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
 and direction: "is_direction rho sigma" and rho: "0<rho" and divides: "rho dvd int l"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and Pface: "in_direction rho sigma P" and Qface: "in_direction rho sigma Q"
 and exact: "op_comp Q P-op_comp P Q=id"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "2\<le>d" and n: "2\<le>n"
 and weights: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n" and cop: "coprime n d"
 and grade: "(int l div rho)*v_degree rho sigma P-(ramified_cut_exponent l rho sigma+int l)*
 int(max_root_mult(cut_poly rho sigma P))<0"


 shows "\<exists>c r s. poly(cut_poly rho sigma P)c=0 \<and>
 rootMultiplicity c(cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P) \<and>
 is_direction r s \<and>0<r \<and>(sigma\<le>0 \<longrightarrow>s<0) \<and>
 (let U=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l P);
 V=ramified_cut_aut l rho sigma c(polynomial_ramified_lift l Q);
 M=rootMultiplicity c(cut_poly rho sigma P); N=rootMultiplicity c(cut_poly rho sigma Q);
 E=((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M,M);
 F=((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 in ramified_weight l r s E=ramified_weight_deg l r s U \<and>
 ramified_weight l r s F=ramified_weight_deg l r s V \<and>
 0<ramified_weight_deg l r s U \<and>0<ramified_weight_deg l r s V \<and>
 ramified_weight_deg l r s V*int d=ramified_weight_deg l r s U*int n \<and>
 fst E-int l*int(snd E)<0 \<and>fst F-int l*int(snd F)<0 \<and>
 (\<exists>BP\<in>ramified_pbw_support l U. snd BP<M \<and>ramified_weight l r s BP=ramified_weight_deg l r s U) \<and>
 (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and>ramified_weight l r s BQ=ramified_weight_deg l r s V))"
 using exactPair_maxRoot_cut_exists_common_face_positive_ratio_and_min_grade
 [OF l P Q direction rho divides Ppos Qpos Pface Qface exact threshold d n weights cop grade]
 by (auto simp: Let_def)

section \<open>Counterexample Cut Face\<close>

lemma negative_face_cut_degree_and_end:
 fixes P::"complex poly_operator"
 assumes l: "0<l" and rho: "0<rho" and divides: "rho dvd int l" and sum: "0<rho+sigma"
 and negative: "\<exists>e\<in>biv_support(leading_form rho sigma P). pair_grade e<0"
 shows "0<degree(cut_poly rho sigma P) \<and>
   ((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P))<0"
proof -
 obtain i j where point: "(i,j)\<in>biv_support(leading_form rho sigma P)"
   and grade: "int i<int j" using negative by (auto simp: pair_grade_def)
 have weight: "pair_weight rho sigma (i,j)=v_degree rho sigma P"
   by (rule conjunct2[OF polynomialFace_point_source_data[OF point]])
 have coefficient: "coeff(cut_poly rho sigma P)j\<noteq>0"
   using point
     by (simp only: cutPoly_coeff_at_face_point[OF rho weight] biv_support_def mem_Collect_eq
         fst_conv snd_conv; blast)
 have bound: "j\<le>degree(cut_poly rho sigma P)" by (rule le_degree[OF coefficient])
 have degree_positive: "0<degree(cut_poly rho sigma P)" using grade bound by arith
 have first: "rho*(int j-int i)>0" by (rule mult_pos_pos[OF rho]) (use grade in arith)
 have second: "0\<le>(rho+sigma)*(int(degree(cut_poly rho sigma P))-int j)"
   by (rule mult_nonneg_nonneg) (use sum bound in auto)
 have identity: "v_degree rho sigma P-(rho+sigma)*int(degree(cut_poly rho sigma P))=
   -rho*(int j-int i)-(rho+sigma)*(int(degree(cut_poly rho sigma P))-int j)"
   using weight by (simp add: pair_weight_def algebra_simps)
 have base: "v_degree rho sigma P-(rho+sigma)*int(degree(cut_poly rho sigma P))<0"
   using identity first second by linarith
 have scaled: "int l*(v_degree rho sigma P-(rho+sigma)*int(degree(cut_poly rho sigma P)))<0"
   by (rule mult_pos_neg) (use l base in auto)
 have cancellation: "rho*(int l div rho)=int l"
   using dvd_mult_div_cancel[OF divides] by (simp only: mult.commute)
 have equality: "rho*(((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P)))=
   int l*(v_degree rho sigma P-(rho+sigma)*int(degree(cut_poly rho sigma P)))"
 proof -
   have expanded: "rho*(((int l div rho)*v_degree rho sigma P)-
     ((int l div rho)*sigma+int l)*int(degree(cut_poly rho sigma P)))=
     (rho*(int l div rho))*v_degree rho sigma P-
     ((rho*(int l div rho))*sigma+rho*int l)*int(degree(cut_poly rho sigma P))"
     by (simp only: right_diff_distrib distrib_left distrib_right mult.assoc)
   show ?thesis
   proof -
     have "rho*(((int l div rho)*v_degree rho sigma P)-
       (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P)))=
       (rho*(int l div rho))*v_degree rho sigma P-
       ((rho*(int l div rho))*sigma+rho*int l)*int(degree(cut_poly rho sigma P))"
       by (simp only: ramified_cut_exponent_def expanded)
     also have "...=int l*v_degree rho sigma P-
       (int l*sigma+rho*int l)*int(degree(cut_poly rho sigma P))"
       by (simp only: cancellation)
     also have "...=int l*(v_degree rho sigma P-
       (rho+sigma)*int(degree(cut_poly rho sigma P)))"
       by (simp only: algebra_simps)
     finally show ?thesis .
   qed
 qed
 have endpoint_negative: "((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P))<0"
 proof -
   have product_negative: "rho*(((int l div rho)*v_degree rho sigma P)-
     (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P)))<0"
     using scaled by (simp only: equality)
   show ?thesis using product_negative rho by (simp only: mult_less_0_iff; arith)
 qed
 show ?thesis using degree_positive endpoint_negative by blast
qed

lemma counterexample_maxRoot_cut_positive_ratio:
 fixes P Q::"complex poly_operator" and d n::nat
 assumes l: "0<l" and pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and rho: "0<rho" and divides: "rho dvd int l"
 and Pdir: "in_direction rho sigma P" and Qdir: "in_direction rho sigma Q"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "2\<le>d" and n: "2\<le>n"
 and ratio: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n" and cop: "coprime n d"
 and negative: "\<exists>e\<in>biv_support(leading_form rho sigma P). pair_grade e<0"
 shows "\<exists>c r s. poly(cut_poly rho sigma P)c=0 \<and>
 rootMultiplicity c (cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P) \<and>
 is_direction r s \<and> 0<r \<and> (sigma\<le>0\<longrightarrow>s<0) \<and>
 (let U=ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P);
      V=ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q);
      M=rootMultiplicity c (cut_poly rho sigma P); N=rootMultiplicity c (cut_poly rho sigma Q);
      E=((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M,M);
      F=((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 in ramified_weight l r s E=ramified_weight_deg l r s U \<and>
    ramified_weight l r s F=ramified_weight_deg l r s V \<and>
    0<ramified_weight_deg l r s U \<and> 0<ramified_weight_deg l r s V \<and>
    ramified_weight_deg l r s V*int d=ramified_weight_deg l r s U*int n \<and>
    fst E-int l*int(snd E)<0 \<and> fst F-int l*int(snd F)<0 \<and>
    (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l r s p=ramified_weight_deg l r s U \<longrightarrow>
      fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)) \<and>
    (\<forall>q\<in>ramified_pbw_support l V. ramified_weight l r s q=ramified_weight_deg l r s V \<longrightarrow>
      fst F-int l*int(snd F)\<le>fst q-int l*int(snd q)) \<and>
    (\<exists>BP\<in>ramified_pbw_support l U. snd BP<M \<and> ramified_weight l r s BP=ramified_weight_deg l r s U) \<and>
    (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and> ramified_weight l r s BQ=ramified_weight_deg l r s V))"
proof -
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and exact: "op_comp Q P-op_comp P Q=id"
   using pair unfolding is_counterexample_pair_def by blast+
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have cut: "0<degree(cut_poly rho sigma P)" and old_end: "((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(degree(cut_poly rho sigma P))<0"
   using negative_face_cut_degree_and_end[OF l rho divides sum negative] by blast+
 have input: "GGVPreliminaryCompanionInput"
   using ggv_preliminary_companion_proved by (simp only: GGVPreliminaryCompanionInput_def)
 have grade: "((int l div rho)*v_degree rho sigma P)-
   (ramified_cut_exponent l rho sigma+int l)*int(max_root_mult(cut_poly rho sigma P))<0"
   by (rule preliminary_companion_maxRoot_cut_grade_negative[OF input l pair direction rho divides Pdir cut old_end])
 have Ppos: "0<v_degree rho sigma P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Qpos: "0<v_degree rho sigma Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 show ?thesis
   using exactPair_maxRoot_cut_exists_common_face_positive_ratio_and_min_grade[
     where l=l and P=P and Q=Q and rho=rho and sigma=sigma and d=d and n=n]
     l P Q direction rho divides Ppos Qpos Pdir Qdir exact threshold d n ratio cop grade
   by (simp only: Let_def; blast)
qed

section \<open>Horizontal Corner Polynomial Descent\<close>

lemma lifted_two_top_orders_InDir:
 fixes T::"complex poly_operator" and E B::"int\<times>nat"
 assumes T: "T\<in>weyl_algebra" and positive: "0<v_degree rho sigma T"
 and E: "E\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 T)"
 and B: "B\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 T)"
 and Et:
   "ramified_weight 1 rho sigma E=ramified_weight_deg 1 rho sigma (polynomial_ramified_lift 1 T)"
 and Bt:
   "ramified_weight 1 rho sigma B=ramified_weight_deg 1 rho sigma (polynomial_ramified_lift 1 T)"
 and order: "snd B<snd E"
 shows "in_direction rho sigma T"
proof -
 have one: "0<(1::nat)" by simp
 obtain i where i: "fst E=int i"
   using polynomialRamifiedLift_support_iff_symbol[OF one T, where k="fst E" and j="snd E"] E
   by (auto simp: prod.collapse)
 obtain j where j: "fst B=int j"
   using polynomialRamifiedLift_support_iff_symbol[OF one T, where k="fst B" and j="snd B"] B
   by (auto simp: prod.collapse)
 have e: "(i,snd E)\<in>biv_support (leading_form rho sigma T)"
   using E Et polynomialRamifiedLift_leading_support_iff[OF one T positive, where i=i and j="snd E"]
   by (simp add: i[symmetric] prod.collapse)
 have b: "(j,snd B)\<in>biv_support (leading_form rho sigma T)"
   using B Bt polynomialRamifiedLift_leading_support_iff[OF one T positive, where i=j and j="snd B"]
   by (simp add: j[symmetric] prod.collapse)
 have distinct: "(i,snd E)\<noteq>(j,snd B)" using order by auto
 have subset: "{(i,snd E),(j,snd B)}\<subseteq>biv_support (leading_form rho sigma T)"
   using e b by auto
 have card: "card {(i,snd E),(j,snd B)}\<le>card(biv_support (leading_form rho sigma T))"
   by (rule card_mono[OF finite_biv_support subset])
 show ?thesis using card distinct by (simp add: in_direction_def)
qed

lemma horizontal_corner_polynomial_descent:
 fixes P Q::"complex poly_operator" and a b d n h::nat
 assumes pair: "is_counterexample_pair P Q" and direction: "is_direction 1 0"
 and Pdir: "in_direction 1 0 P" and Qdir: "in_direction 1 0 Q"
 and d: "1<d" and n: "1<n" and h: "2\<le>h"
 and a: "a=d*(h-1)" and b: "b=d*h"
 and endpt: "(a,b)\<in>biv_support (leading_form 1 0 P)"
 and minimum: "\<And>e. e\<in>biv_support (leading_form 1 0 P) \<Longrightarrow> pair_grade(a,b)\<le>pair_grade e"
 and weights: "v_degree 1 0 Q*int d=v_degree 1 0 P*int n" and cop: "coprime n d"
 shows "\<exists>c R S r s. is_counterexample_pair R S \<and> is_direction r s \<and> 0<r \<and> s<0 \<and>
   polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P) \<and>
   polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q) \<and>
   in_direction r s R \<and> in_direction r s S \<and>
   (a,b)\<in>biv_support (leading_form r s R) \<and>
   (\<forall>e\<in>biv_support (leading_form r s R). pair_grade(a,b)\<le>pair_grade e) \<and>
   0<v_degree r s R \<and> 0<v_degree r s S \<and>
   v_degree r s S*int d=v_degree r s R*int n"
proof -
 have one: "0<(1::nat)" by simp
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
   using pair unfolding is_counterexample_pair_def by blast+
 have exact: "op_comp Q P-op_comp P Q=id"
   using pair unfolding is_counterexample_pair_def by blast
 have Ppos: "0<v_degree 1 0 P"
   by (rule counterexample_vDeg_pos_all_directions[OF pair direction])
 have Qpos: "0<v_degree 1 0 Q"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF pair] direction])
 have sum: "1<v_degree 1 0 P+v_degree 1 0 Q" using Ppos Qpos by arith
 have hom: "weighted_homogeneous 1 0 (v_degree 1 0 P) (leading_form 1 0 P)"
   unfolding leading_form_def by (rule weighted_component_homogeneous)
 have endpoint_weight: "pair_weight 1 0 (a,b)=v_degree 1 0 P"
   using hom endpt unfolding weighted_homogeneous_def by blast
 have weight: "v_degree 1 0 P=int a"
   using endpoint_weight
     by (simp only: pair_weight_def fst_conv snd_conv mult_1_left mult_zero_left add_0_right)
 have maximum: "max_root_mult(cut_poly 1 0 P)=b"
   by (rule horizontal_corner_maxRoot_eq_degree[OF pair direction Pdir Qdir d n h a b endpt minimum weights cop])
 have ab: "a<b" using a b d h by simp
 have negative: "((int 1 div 1)*v_degree 1 0 P)-
   (ramified_cut_exponent 1 1 0+int 1)*int(max_root_mult(cut_poly 1 0 P))<0"
   using ab by (simp add: ramified_cut_exponent_def maximum weight)
 obtain c r s BP BQ where selected: "rootMultiplicity c (cut_poly 1 0 P)=max_root_mult(cut_poly 1 0 P)"
 and newdir: "is_direction r s" and r: "0<r" and s: "s<0"
 and Et: "ramified_weight 1 r s (v_degree 1 0 P,rootMultiplicity c (cut_poly 1 0 P))=
   ramified_weight_deg 1 r s (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P))"
 and Ft: "ramified_weight 1 r s (v_degree 1 0 Q,rootMultiplicity c (cut_poly 1 0 Q))=
   ramified_weight_deg 1 r s (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q))"
 and ratio: "ramified_weight_deg 1 r s (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q))*int d=
   ramified_weight_deg 1 r s (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P))*int n"
 and BP: "BP\<in>ramified_pbw_support 1 (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P))"
 and BPlow: "snd BP<rootMultiplicity c (cut_poly 1 0 P)"
 and BPt:
   "ramified_weight 1 r s BP=ramified_weight_deg 1 r s (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P))"
 and BQ: "BQ\<in>ramified_pbw_support 1 (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q))"
 and BQlow: "snd BQ<rootMultiplicity c (cut_poly 1 0 Q)"
 and BQt:
   "ramified_weight 1 r s BQ=ramified_weight_deg 1 r s (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q))"
   using exactPair_maxRoot_cut_exists_common_face_positive_ratio[where l=1 and P=P and Q=Q and rho=1 and sigma=0 and d=d and n=n]
     one P Q direction Ppos Qpos Pdir Qdir exact sum d n weights cop negative
   by (auto simp: Let_def ramified_cut_exponent_def)
 obtain R S where newpair: "is_counterexample_pair R S"
 and liftR: "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P)"
 and liftS: "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q)"
   using horizontal_cut_recovers_polynomial_counterexample[OF pair, where c=c] by blast
 have R: "R\<in>weyl_algebra" and S: "S\<in>weyl_algebra"
   using newpair unfolding is_counterexample_pair_def by blast+
 have Rpos: "0<v_degree r s R"
   by (rule counterexample_vDeg_pos_all_directions[OF newpair newdir])
 have Spos: "0<v_degree r s S"
   by (rule counterexample_vDeg_pos_all_directions[OF isCounterexamplePair_swap_neg[OF newpair] newdir])
 have cut_endpointP: "(int a,b)\<in>ramified_pbw_support 1
   (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P))"
   using polynomialRamifiedCut_root_start_on_old_face[where l=1 and P=P and rho=1 and sigma=0 and i=a and j=b and c=c, simplified]
     one P endpt by (auto simp: ramified_cut_exponent_def selected maximum weight)
 have endpointP: "(int a,b)\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 R)"
   using cut_endpointP by (simp only: liftR)
 have nonemptyQ: "biv_support (leading_form 1 0 Q)\<noteq>{}"
   using Qdir by (auto simp: in_direction_def)
 obtain i j where Qend: "(i,j)\<in>biv_support (leading_form 1 0 Q)"
   using nonemptyQ by (metis all_not_in_conv prod.exhaust)
 have cut_endpointQ: "(v_degree 1 0 Q,rootMultiplicity c (cut_poly 1 0 Q))
   \<in>ramified_pbw_support 1 (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q))"
   using polynomialRamifiedCut_root_start_on_old_face[where l=1 and P=Q and rho=1 and sigma=0 and i=i and j=j and c=c, simplified]
     one Q Qend by (auto simp: ramified_cut_exponent_def)
 have endpointQ: "(v_degree 1 0 Q,rootMultiplicity c (cut_poly 1 0 Q))
   \<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 S)"
   using cut_endpointQ by (simp only: liftS)
 have EPtop:
   "ramified_weight 1 r s (int a,b)=ramified_weight_deg 1 r s (polynomial_ramified_lift 1 R)"
   using Et by (simp only: selected maximum weight liftR)
 have EQtop: "ramified_weight 1 r s (v_degree 1 0 Q,rootMultiplicity c (cut_poly 1 0 Q))=
   ramified_weight_deg 1 r s (polynomial_ramified_lift 1 S)"
   using Ft by (simp only: liftS)
 have BP': "BP\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 R)"
   using BP by (simp only: liftR)
 have BPt': "ramified_weight 1 r s BP=ramified_weight_deg 1 r s (polynomial_ramified_lift 1 R)"
   using BPt by (simp only: liftR)
 have BQ': "BQ\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 S)"
   using BQ by (simp only: liftS)
 have BQt': "ramified_weight 1 r s BQ=ramified_weight_deg 1 r s (polynomial_ramified_lift 1 S)"
   using BQt by (simp only: liftS)
 have endpoint: "(a,b)\<in>biv_support (leading_form r s R)"
   using polynomialRamifiedLift_leading_support_iff[OF one R Rpos, where i=a and j=b] endpointP
     EPtop
     by simp
 have Rdir: "in_direction r s R"
   by (rule lifted_two_top_orders_InDir[OF R Rpos endpointP BP' EPtop BPt'])
      (use BPlow in \<open>simp add: selected maximum\<close>)
 have Sdir: "in_direction r s S"
   by (rule lifted_two_top_orders_InDir[OF S Spos endpointQ BQ' EQtop BQt']) (use BQlow in simp)
 have oldupper: "ramified_weight 1 1 0 (u,j)\<le>int a"
   if "(u,j)\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 P)" for u j
   using polynomialRamifiedLift_weight_le_scaled_vDeg[OF one P, where rho=1 and sigma=0 and u=u and n=j] that
   by (simp add: weight)
 have upper: "u\<le>int a" if "(u,j)\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 R)" for u j
 proof -
   have member:
     "(u,j)\<in>ramified_pbw_support 1 (ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P))"
     using that by (simp only: liftR)
   have "ramified_weight 1 1 0 (u,j)\<le>1*int a"
     by (rule ramified_cut_aut_weight_upper[where r="int a", OF one polynomial_ramified_lift_carrier _ _ _ _ member])
        (use oldupper in auto)
   then show ?thesis by (simp add: ramified_weight_def)
 qed
 have sumnew: "0<r+s" using newdir by (simp add: is_direction_def)
 have minnew: "pair_grade(a,b)\<le>pair_grade e" if e: "e\<in>biv_support (leading_form r s R)" for e
 proof -
   have bridge: "(int(fst e),snd e)\<in>ramified_pbw_support 1 (polynomial_ramified_lift 1 R) \<and>
     ramified_weight 1 r s (int(fst e),snd e)=ramified_weight_deg 1 r s (polynomial_ramified_lift 1 R)"
     using polynomialRamifiedLift_leading_support_iff[OF one R Rpos, where i="fst e" and j="snd e"]
       e
     by (simp add: prod.collapse)
   have x: "int(fst e)\<le>int a" by (rule upper[OF conjunct1[OF bridge]])
   have same: "r*(int(fst e)-int a)+s*(int(snd e)-int b)=0"
     using conjunct2[OF bridge] EPtop by (simp add: ramified_weight_def algebra_simps; linarith)
   have y: "int(snd e)\<le>int b"
   proof (rule ccontr)
     assume "\<not>int(snd e)\<le>int b"
     then have delta: "0<int(snd e)-int b" by arith
     have negative: "s*(int(snd e)-int b)<0" by (rule mult_neg_pos[OF s delta])
     have nonpositive: "r*(int(fst e)-int a)\<le>0"
       by (rule mult_nonneg_nonpos) (use r x in auto)
     show False using same negative nonpositive by arith
   qed
   have nonnegative: "0\<le>(r+s)*(int b-int(snd e))"
     by (rule mult_nonneg_nonneg) (use sumnew y in auto)
   have identity: "r*((int(fst e)-int(snd e))-(int a-int b))=
     (r+s)*(int b-int(snd e))"
     using same by (simp add: algebra_simps; linarith)
   have grade: "int a-int b\<le>int(fst e)-int(snd e)"
   proof (rule ccontr)
     assume "\<not>int a-int b\<le>int(fst e)-int(snd e)"
     then have delta: "(int(fst e)-int(snd e))-(int a-int b)<0" by arith
     have "r*((int(fst e)-int(snd e))-(int a-int b))<0" by (rule mult_pos_neg[OF r delta])
     then show False using identity nonnegative by arith
   qed
   show ?thesis using grade by (simp add: pair_grade_def)
 qed
 have ratioNew: "v_degree r s S*int d=v_degree r s R*int n"
   using ratio by (simp only: liftR[symmetric] liftS[symmetric]
     polynomialRamifiedLift_weightDeg_scaled_of_pos[OF one R Rpos]
     polynomialRamifiedLift_weightDeg_scaled_of_pos[OF one S Spos]; simp)
 have minimum_new: "\<forall>e\<in>biv_support (leading_form r s R). pair_grade(a,b)\<le>pair_grade e"
   by (intro ballI, rule minnew, assumption)
 show ?thesis
   by (intro exI[where x=c] exI[where x=R] exI[where x=S] exI[where x=r] exI[where x=s] conjI;
       fact newpair newdir r s liftR liftS Rdir Sdir endpoint minimum_new Rpos Spos ratioNew)
qed

section \<open>GGV Polynomial Corner Proved\<close>

lemma coprime_positive_weight_ratio_neither_dvd:
 fixes wP wQ::int and n d::nat
 assumes P: "0<wP" and Q: "0<wQ" and n: "1<n" and d: "1<d"
 and cop: "coprime n d" and ratio: "wQ*int d=wP*int n"
 shows "\<not>wP dvd wQ \<and> \<not>wQ dvd wP"
proof (intro conjI notI)
 assume "wP dvd wQ"
 then obtain k where k: "wQ=wP*k" by (elim dvdE)
 have cancel: "wP*(k*int d)=wP*int n" using ratio by (simp add: k mult.assoc)
 have equation: "k*int d=int n" using cancel P by simp
 have dividesZ: "int d dvd int n" using equation by (metis dvd_triv_right)
 have divides: "d dvd n" using dividesZ by simp
 have "d dvd gcd n d" using divides by simp
 then have "d dvd 1" using cop by (simp add: coprime_iff_gcd_eq_1)
 then show False using d by simp
next
 assume "wQ dvd wP"
 then obtain k where k: "wP=wQ*k" by (elim dvdE)
 have cancel: "wQ*int d=wQ*(k*int n)" using ratio by (simp add: k mult.assoc)
 have equation: "int d=k*int n" using cancel Q by simp
 have dividesZ: "int n dvd int d" using equation by (metis dvd_triv_right)
 have divides: "n dvd d" using dividesZ by simp
 have "n dvd gcd n d" using divides by simp
 then have "n dvd 1" using cop by (simp add: coprime_iff_gcd_eq_1)
 then show False using n by simp
qed

lemma ggv_polynomial_corner_proved:
 "\<forall>P Q::complex poly_operator. \<forall>rho sigma::int. \<forall>a b n d h::nat.
 is_counterexample_pair P Q \<longrightarrow> is_direction rho sigma \<longrightarrow> sigma\<le>0 \<longrightarrow>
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
 and sigma: "sigma\<le>0" and Pdir: "in_direction rho sigma P" and Qdir: "in_direction rho sigma Q"
 and Ppos: "0<v_degree rho sigma P" and Qpos: "0<v_degree rho sigma Q"
 and nd1: "\<not>v_degree rho sigma P dvd v_degree rho sigma Q"
 and nd2: "\<not>v_degree rho sigma Q dvd v_degree rho sigma P"
 and endpt: "(a,b)\<in>biv_support (leading_form rho sigma P)"
 and minimum: "\<forall>e\<in>biv_support (leading_form rho sigma P). pair_grade(a,b)\<le>pair_grade e"
 and ratio: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n"
 and n: "1<n" and d: "1<d" and cop: "coprime n d" and h: "2\<le>h"
 and corner: "(of_nat a::rat)/ of_nat d= of_nat h-1 \<and> (of_nat b::rat)/ of_nat d= of_nat h"
 have minimum_rule: "pair_grade(a,b)\<le>pair_grade e"
   if "e\<in>biv_support (leading_form rho sigma P)" for e
   using minimum that by blast
 show False
 proof (cases "sigma<0")
   case True
   have forbidden: "\<not>((of_nat a::rat)/ of_nat d= of_nat h-1 \<and> (of_nat b::rat)/ of_nat d= of_nat h)"
     by (rule ggv_strict_negative_corner_proved[rule_format,
       OF pair direction True Pdir Qdir Ppos Qpos nd1 nd2 endpt minimum_rule ratio n d cop h])
   show False using forbidden corner by contradiction
 next
   case False
   have zero: "sigma=0" using sigma False by arith
   have rhopos: "0<rho" using direction by (simp add: is_direction_def zero)
   have gcd_clause: "gcd(nat(abs rho))(nat(abs sigma))=1"
     using direction unfolding is_direction_def by (rule conjunct1)
   have gcd_zero_nat: "gcd (x::nat) 0=x" for x by simp
   have primitive: "nat(abs rho)=1" using gcd_clause
     by (simp only: zero abs_zero nat_0 gcd_zero_nat)
   have absolute: "abs rho=rho" by (rule abs_of_pos[OF rhopos])
   have nat_rho: "nat rho=1" using primitive by (simp only: absolute)
   have nonnegative_rho: "0\<le>rho" using rhopos by arith
   have cast_rho: "int(nat rho)=int 1" by (rule arg_cong[OF nat_rho])
   have one: "rho=1" using cast_rho
     by (simp only: int_nat_eq nonnegative_rho if_True of_nat_1)
   have direction0: "is_direction 1 0" using direction by (simp only: one zero)
   have Pdir0: "in_direction 1 0 P" and Qdir0: "in_direction 1 0 Q"
     using Pdir Qdir by (simp_all only: one zero)
   have endpt0: "(a,b)\<in>biv_support (leading_form 1 0 P)"
     using endpt by (simp only: one zero)
   have min0: "pair_grade(a,b)\<le>pair_grade e" if "e\<in>biv_support (leading_form 1 0 P)" for e
     using minimum that by (simp only: one zero; blast)
   have ratio0: "v_degree 1 0 Q*int d=v_degree 1 0 P*int n"
     using ratio by (simp only: one zero)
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
   obtain c R S r s where newpair: "is_counterexample_pair R S" and newdir: "is_direction r s"
   and r: "0<r" and s: "s<0"
   and liftR: "polynomial_ramified_lift 1 R=ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 P)"
   and liftS: "polynomial_ramified_lift 1 S=ramified_cut_aut 1 1 0 c (polynomial_ramified_lift 1 Q)"
   and Rdir: "in_direction r s R" and Sdir: "in_direction r s S"
   and endpoint: "(a,b)\<in>biv_support (leading_form r s R)"
   and min: "\<forall>e\<in>biv_support (leading_form r s R). pair_grade(a,b)\<le>pair_grade e"
   and Rpos: "0<v_degree r s R" and Spos: "0<v_degree r s S"
   and ratioNew: "v_degree r s S*int d=v_degree r s R*int n"
     using horizontal_corner_polynomial_descent[OF pair direction0 Pdir0 Qdir0 d n h a b endpt0 min0 ratio0 cop]
     by blast
   have neither: "\<not>v_degree r s R dvd v_degree r s S \<and> \<not>v_degree r s S dvd v_degree r s R"
     by (rule coprime_positive_weight_ratio_neither_dvd[OF Rpos Spos n d cop ratioNew])
   have new_minimum_rule: "pair_grade(a,b)\<le>pair_grade e"
     if "e\<in>biv_support (leading_form r s R)" for e
     using min that by blast
   have forbidden: "\<not>((of_nat a::rat)/ of_nat d= of_nat h-1 \<and> (of_nat b::rat)/ of_nat d= of_nat h)"
     by (rule ggv_strict_negative_corner_proved[rule_format, OF newpair newdir s Rdir Sdir
       Rpos Spos conjunct1[OF neither] conjunct2[OF neither] endpoint new_minimum_rule ratioNew n d cop h])
   show False using forbidden corner by contradiction
 qed
qed

section \<open>Cut Corner Normalized Configuration\<close>

lemma counterexample_normalized_cut_corner_configuration:
 fixes P Q::"complex poly_operator" and l u v d n h::nat and rho sigma::int
 assumes l: "0<l" and pair: "is_counterexample_pair P Q" and direction: "is_direction rho sigma"
 and rho: "0<rho" and sigma: "sigma\<le>0" and index: "int l=rho"
 and Pdir: "in_direction rho sigma P" and Qdir: "in_direction rho sigma Q"
 and threshold: "rho+sigma<v_degree rho sigma P+v_degree rho sigma Q"
 and d: "1<d" and n: "1<n" and h: "2\<le>h"
 and ratio: "v_degree rho sigma Q*int d=v_degree rho sigma P*int n" and cop: "coprime n d"
 and negative: "\<exists>e\<in>biv_support(leading_form rho sigma P). pair_grade e<0"
 and point: "(u,v)\<in>biv_support(leading_form rho sigma P)"
 and corner: "((of_nat u+((of_nat v::rat)- of_nat(max_root_mult(cut_poly rho sigma P))) * of_int sigma/ of_int rho)/ of_nat d=
   of_nat h-1/ of_int rho) \<and> (of_nat(max_root_mult(cut_poly rho sigma P))::rat)/ of_nat d= of_nat h"
 shows "\<exists>c r s. poly(cut_poly rho sigma P)c=0 \<and>
 rootMultiplicity c (cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P) \<and>
 is_direction r s \<and> 0<r \<and> s<0 \<and>
 (let U=ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P);
      V=ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q);
      N=rootMultiplicity c (cut_poly rho sigma Q);
      E=(int d*(int h*int l-1),d*h);
      F=((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 in E\<in>ramified_pbw_support l U \<and> F\<in>ramified_pbw_support l V \<and>
    ramified_weight l r s E=ramified_weight_deg l r s U \<and>
    ramified_weight l r s F=ramified_weight_deg l r s V \<and>
    0<ramified_weight_deg l r s U \<and> 0<ramified_weight_deg l r s V \<and>
    ramified_weight_deg l r s V*int d=ramified_weight_deg l r s U*int n \<and>
    \<not>ramified_weight_deg l r s U dvd ramified_weight_deg l r s V \<and>
    \<not>ramified_weight_deg l r s V dvd ramified_weight_deg l r s U \<and>
    int l*(r+s)<ramified_weight_deg l r s U+ramified_weight_deg l r s V \<and>
    laurent_comp V U-laurent_comp U V=id \<and>
    fst E-int l*int(snd E)<0 \<and> fst F-int l*int(snd F)<0 \<and>
    (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l r s p=ramified_weight_deg l r s U \<longrightarrow>
      fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)) \<and>
    (\<forall>q\<in>ramified_pbw_support l V. ramified_weight l r s q=ramified_weight_deg l r s V \<longrightarrow>
      fst F-int l*int(snd F)\<le>fst q-int l*int(snd q)) \<and>
    (\<exists>BP\<in>ramified_pbw_support l U. snd BP<d*h \<and> ramified_weight l r s BP=ramified_weight_deg l r s U) \<and>
    (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and> ramified_weight l r s BQ=ramified_weight_deg l r s V))"
proof -
 have divides: "rho dvd int l" by (simp only: index dvd_refl)
 have dp: "0<d" and d2: "2\<le>d" and n2: "2\<le>n" using d n by arith+
 have sum: "0<rho+sigma" using direction by (simp add: is_direction_def)
 have P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra" and exact: "op_comp Q P-op_comp P Q=id"
   using pair unfolding is_counterexample_pair_def by blast+
 obtain c r s where root: "poly(cut_poly rho sigma P)c=0"
 and selected: "rootMultiplicity c (cut_poly rho sigma P)=max_root_mult(cut_poly rho sigma P)"
 and newdir: "is_direction r s" and r: "0<r" and sign: "sigma\<le>0\<longrightarrow>s<0"
 and data: "let U=ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P);
      V=ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q);
      M=rootMultiplicity c (cut_poly rho sigma P); N=rootMultiplicity c (cut_poly rho sigma Q);
      E=((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int M,M);
      F=((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int N,N)
 in ramified_weight l r s E=ramified_weight_deg l r s U \<and>
    ramified_weight l r s F=ramified_weight_deg l r s V \<and>
    0<ramified_weight_deg l r s U \<and> 0<ramified_weight_deg l r s V \<and>
    ramified_weight_deg l r s V*int d=ramified_weight_deg l r s U*int n \<and>
    fst E-int l*int(snd E)<0 \<and> fst F-int l*int(snd F)<0 \<and>
    (\<forall>p\<in>ramified_pbw_support l U. ramified_weight l r s p=ramified_weight_deg l r s U \<longrightarrow>
      fst E-int l*int(snd E)\<le>fst p-int l*int(snd p)) \<and>
    (\<forall>q\<in>ramified_pbw_support l V. ramified_weight l r s q=ramified_weight_deg l r s V \<longrightarrow>
      fst F-int l*int(snd F)\<le>fst q-int l*int(snd q)) \<and>
    (\<exists>BP\<in>ramified_pbw_support l U. snd BP<M \<and> ramified_weight l r s BP=ramified_weight_deg l r s U) \<and>
    (\<exists>BQ\<in>ramified_pbw_support l V. snd BQ<N \<and> ramified_weight l r s BQ=ramified_weight_deg l r s V)"
   using counterexample_maxRoot_cut_positive_ratio[OF l pair direction rho divides Pdir Qdir threshold d2 n2 ratio cop negative]
     by blast
 let ?U="ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P)"
 let ?V="ramified_cut_aut l rho sigma c (polynomial_ramified_lift l Q)"
 let ?N="rootMultiplicity c (cut_poly rho sigma Q)"
 let ?E="(int d*(int h*int l-1),d*h)"
 let ?F="((int l div rho)*v_degree rho sigma Q-ramified_cut_exponent l rho sigma*int ?N,?N)"
 have coordinates: "((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*
   int(rootMultiplicity c (cut_poly rho sigma P)),rootMultiplicity c (cut_poly rho sigma P))=?E"
   by (rule normalized_maxRoot_cut_endpoint[OF rho index dp point selected corner])
 have order: "rootMultiplicity c (cut_poly rho sigma P)=d*h"
   using arg_cong[where f=snd, OF coordinates] by (simp only: snd_conv)
 note oldP = polynomialRamifiedCut_root_start_on_old_face[
   where l=l and P=P and rho=rho and sigma=sigma and i=u and j=v and c=c,
   simplified, OF l P rho divides sum point]
 have Epoint: "?E\<in>ramified_pbw_support l ?U"
   using conjunct1[OF oldP] by (simp only: coordinates)
 have Qnonempty: "biv_support(leading_form rho sigma Q)\<noteq>{}"
   using Qdir by (auto simp: in_direction_def)
 obtain i j where Qpoint: "(i,j)\<in>biv_support(leading_form rho sigma Q)"
   using Qnonempty by (metis all_not_in_conv prod.exhaust)
 note oldQ = polynomialRamifiedCut_root_start_on_old_face[
   where l=l and P=Q and rho=rho and sigma=sigma and i=i and j=j and c=c,
   simplified, OF l Q rho divides sum Qpoint]
 have Fpoint: "?F\<in>ramified_pbw_support l ?V"
   by (rule conjunct1[OF oldQ])
 have U: "?U\<in>ramified_operator_algebra l" and V: "?V\<in>ramified_operator_algebra l"
   by (rule ramified_cut_aut_mem[OF l polynomial_ramified_lift_carrier])+
 have comm: "laurent_comp ?V ?U-laurent_comp ?U ?V=id"
   by (rule ramified_cut_aut_exact_pair[OF l polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier polynomial_ramified_lift_bracket_one[OF l P Q exact]])
 have Et: "ramified_weight l r s ?E=ramified_weight_deg l r s ?U"
 and Upos: "0<ramified_weight_deg l r s ?U" and Vpos: "0<ramified_weight_deg l r s ?V"
 and newratio: "ramified_weight_deg l r s ?V*int d=ramified_weight_deg l r s ?U*int n"
   using data by (simp only: Let_def coordinates; blast)+
 have newsum: "0<r+s" using newdir by (simp add: is_direction_def)
 have strict: "int l*(r+s)<ramified_weight_deg l r s ?U+ramified_weight_deg l r s ?V"
   by (rule ramified_corner_exact_pair_weight_sum_strict[where E="?E", OF l r newsum U V Et d n h _ _ Upos newratio comm]) simp_all
 have nondiv: "\<not>ramified_weight_deg l r s ?U dvd ramified_weight_deg l r s ?V \<and>
   \<not>ramified_weight_deg l r s ?V dvd ramified_weight_deg l r s ?U"
   by (rule coprime_positive_weight_ratio_neither_dvd[OF Upos Vpos n d cop newratio])
 show ?thesis by (rule exI[where x=c], rule exI[where x=r], rule exI[where x=s])
   (use root selected newdir r sign sigma data coordinates order Epoint Fpoint comm strict nondiv
       in \<open>simp only: Let_def; blast\<close>)
qed

end
