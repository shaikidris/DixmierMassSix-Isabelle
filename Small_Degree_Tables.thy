theory Small_Degree_Tables
  imports Main
begin

text \<open>Small-degree coordinate tables, direction arithmetic, companion properness, and
coordinate adapters.\<close>

section \<open>Small Degree Coordinate Tables\<close>

text \<open>Finite coordinate tables enumerating the small-degree arithmetic cases for
possible counterexample pairs, verified by kernel simplification.\<close>

definition small_pair_list :: "(nat\<times>nat) list" where
 "small_pair_list=filter (\<lambda>p. 2<fst p \<and> fst p<snd p \<and> fst p+snd p\<le>15)
   [(u,v). u\<leftarrow>[0..<16], v\<leftarrow>[0..<16]]"
definition smallPairs :: "(nat\<times>nat) set" where
 "smallPairs=set small_pair_list"

definition factor_pair_block :: "(nat\<times>nat) \<Rightarrow> ((nat\<times>nat)\<times>(nat\<times>nat)) list" where
 "factor_pair_block p=filter (\<lambda>q. 2\<le>fst(snd q) \<and> fst(snd q)<fst(fst q) \<and>
   snd(snd q)<snd(fst q) \<and> fst(snd q)*snd(fst q)=snd(snd q)*fst(fst q))
   [(p,(f1,f2)). f1\<leftarrow>[0..<16], f2\<leftarrow>[0..<16]]"
definition factor_pair_list :: "((nat\<times>nat)\<times>(nat\<times>nat)) list" where
 "factor_pair_list=concat(map factor_pair_block small_pair_list)"
definition factorPairs :: "((nat\<times>nat)\<times>(nat\<times>nat)) set" where
 "factorPairs=set factor_pair_list"

lemma set_concat_map_membership:
 "z\<in>set(concat(map f xs)) \<longleftrightarrow> (\<exists>x\<in>set xs. z\<in>set(f x))"
 by (simp only: set_concat set_map UN_iff image_iff; blast)

lemma smallPairs_membership:
 "p\<in>smallPairs \<longleftrightarrow> fst p<16 \<and> snd p<16 \<and> 2<fst p \<and>
   fst p<snd p \<and> fst p+snd p\<le>15"
 by (cases p)
    (auto simp: smallPairs_def small_pair_list_def set_concat_map_membership image_iff; arith)

lemma factorPairs_membership:
 "p\<in>factorPairs \<longleftrightarrow> fst p\<in>smallPairs \<and> fst(snd p)<16 \<and>
   snd(snd p)<16 \<and> 2\<le>fst(snd p) \<and> fst(snd p)<fst(fst p) \<and>
   snd(snd p)<snd(fst p) \<and> fst(snd p)*snd(fst p)=snd(snd p)*fst(fst p)"
 by (cases p; cases "snd p")
    (auto simp: factorPairs_def factor_pair_list_def factor_pair_block_def smallPairs_def
      set_concat_map_membership image_iff)

lemma small_degree_upt_split_le:
  "a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> [a..<c] = [a..<b] @ [b..<c]"
  using upt_add_eq_append[of a b "c - b"] by simp

lemma small_pair_list_bounded:
  "small_pair_list = [(u,v). u\<leftarrow>[3..<8], v\<leftarrow>[Suc u..<16 - u]]"
proof -
  let ?P = "\<lambda>p::nat\<times>nat. 2<fst p \<and> fst p<snd p \<and> fst p+snd p\<le>15"
  have u_split: "[0..<16] = [0..<3] @ [3..<8] @ [8..<16]"
    using small_degree_upt_split_le[of 0 3 16] small_degree_upt_split_le[of 3 8 16] by simp
  have z1: "concat (map (\<lambda>u. filter ?P (map (Pair u) [0..<16])) [0..<3]) = []"
    by (auto simp: filter_empty_conv)
  have z2: "concat (map (\<lambda>u. filter ?P (map (Pair u) [0..<16])) [8..<16]) = []"
    by (auto simp: filter_empty_conv)
  have inner: "3 \<le> u \<Longrightarrow> u < 8 \<Longrightarrow>
    filter ?P (map (Pair u) [0..<16]) = map (Pair u) [Suc u..<16 - u]" for u
  proof -
    assume u3: "3 \<le> u" and u8: "u < 8"
    have v_split: "[0..<16] = [0..<Suc u] @ [Suc u..<16 - u] @ [16 - u..<16]"
      using small_degree_upt_split_le[of 0 "Suc u" 16]
        small_degree_upt_split_le[of "Suc u" "16 - u" 16] u3 u8 by simp
    have p1: "filter ?P (map (Pair u) [0..<Suc u]) = []" by (auto simp: filter_empty_conv)
    have p2: "filter ?P (map (Pair u) [Suc u..<16 - u]) = map (Pair u) [Suc u..<16 - u]"
      using u3 u8 by (auto simp: filter_id_conv)
    have p3: "filter ?P (map (Pair u) [16 - u..<16]) = []"
      using u3 u8 by (auto simp: filter_empty_conv)
    show ?thesis
      by (subst v_split) (simp only: map_append filter_append p1 p2 p3 append_Nil append_Nil2)
  qed
  have "small_pair_list = concat (map (\<lambda>u. filter ?P (map (Pair u) [0..<16])) [0..<16])"
    by (simp only: small_pair_list_def filter_concat map_map comp_def)
  also have "... = concat (map (\<lambda>u. filter ?P (map (Pair u) [0..<16])) [3..<8])"
    by (subst (2) u_split) (simp only: map_append concat_append z1 z2 append_Nil append_Nil2)
  also have "... = [(u,v). u\<leftarrow>[3..<8], v\<leftarrow>[Suc u..<16 - u]]"
    by (intro arg_cong[of _ _ concat] map_cong refl) (auto intro: inner)
  finally show ?thesis .
qed

lemma factor_pair_block_bounded:
  "2 \<le> u \<Longrightarrow> u \<le> 16 \<Longrightarrow> v \<le> 16 \<Longrightarrow> factor_pair_block (u,v) =
    filter (\<lambda>q. fst(snd q)*v = snd(snd q)*u)
      [((u,v),(f1,f2)). f1\<leftarrow>[2..<u], f2\<leftarrow>[0..<v]]"
proof -
  assume u2: "2 \<le> u" and u16: "u \<le> 16" and v16: "v \<le> 16"
  let ?P = "\<lambda>q::(nat\<times>nat)\<times>(nat\<times>nat). 2\<le>fst(snd q) \<and> fst(snd q)<fst(fst q) \<and>
    snd(snd q)<snd(fst q) \<and> fst(snd q)*snd(fst q)=snd(snd q)*fst(fst q)"
  have f1_split: "[0..<16] = [0..<2] @ [2..<u] @ [u..<16]"
    using small_degree_upt_split_le[OF _ u16, of 0]
      small_degree_upt_split_le[OF _ u2, of 0] by simp
  have f2_split: "[0..<16] = [0..<v] @ [v..<16]"
    using small_degree_upt_split_le[OF _ v16, of 0] by simp
  have z1: "concat (map (\<lambda>f1. filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<16])) [0..<2]) = []"
    by (auto simp: filter_empty_conv)
  have z2: "concat (map (\<lambda>f1. filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<16])) [u..<16]) = []"
    by (auto simp: filter_empty_conv)
  have inner: "2 \<le> f1 \<Longrightarrow> f1 < u \<Longrightarrow>
    filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<16]) =
    filter (\<lambda>q. fst(snd q)*v = snd(snd q)*u) (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<v])" for f1
  proof -
    assume f1a: "2 \<le> f1" and f1b: "f1 < u"
    have hi: "filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [v..<16]) = []"
      by (auto simp: filter_empty_conv)
    have lo: "filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<v]) =
      filter (\<lambda>q. fst(snd q)*v = snd(snd q)*u) (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<v])"
      using f1a f1b by (auto intro!: filter_cong)
    show ?thesis by (subst f2_split) (simp only: map_append filter_append hi lo append_Nil2)
  qed
  have "factor_pair_block (u,v) =
    concat (map (\<lambda>f1. filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<16])) [0..<16])"
    by (simp only: factor_pair_block_def filter_concat map_map comp_def)
  also have "... = concat (map (\<lambda>f1. filter ?P (map (\<lambda>f2. ((u,v),(f1,f2))) [0..<16])) [2..<u])"
    by (subst (2) f1_split) (simp only: map_append concat_append z1 z2 append_Nil append_Nil2)
  also have "... = filter (\<lambda>q. fst(snd q)*v = snd(snd q)*u)
    [((u,v),(f1,f2)). f1\<leftarrow>[2..<u], f2\<leftarrow>[0..<v]]"
    by (simp only: filter_concat map_map comp_def,
      intro arg_cong[of _ _ concat] map_cong refl, auto intro: inner)
  finally show ?thesis .
qed

lemma small_pair_list_evaluation:
 "small_pair_list=[
   (3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),
   (4,8),(4,9),(4,10),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),
   (7,8)]"
 by (simp only: small_pair_list_bounded) (simp add: upt_rec)

lemma factor_block_3_4:
 "factor_pair_block (3,4)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_5:
 "factor_pair_block (3,5)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_6:
 "factor_pair_block (3,6)=[((3,6),(2,4))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_7:
 "factor_pair_block (3,7)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_8:
 "factor_pair_block (3,8)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_9:
 "factor_pair_block (3,9)=[((3,9),(2,6))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_10:
 "factor_pair_block (3,10)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_11:
 "factor_pair_block (3,11)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_3_12:
 "factor_pair_block (3,12)=[((3,12),(2,8))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_5:
 "factor_pair_block (4,5)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_6:
 "factor_pair_block (4,6)=[((4,6),(2,3))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_7:
 "factor_pair_block (4,7)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_8:
 "factor_pair_block (4,8)=[((4,8),(2,4)),((4,8),(3,6))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_9:
 "factor_pair_block (4,9)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_10:
 "factor_pair_block (4,10)=[((4,10),(2,5))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_4_11:
 "factor_pair_block (4,11)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_5_6:
 "factor_pair_block (5,6)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_5_7:
 "factor_pair_block (5,7)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_5_8:
 "factor_pair_block (5,8)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_5_9:
 "factor_pair_block (5,9)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_5_10:
 "factor_pair_block (5,10)=[((5,10),(2,4)),((5,10),(3,6)),((5,10),(4,8))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_6_7:
 "factor_pair_block (6,7)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_6_8:
 "factor_pair_block (6,8)=[((6,8),(3,4))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_6_9:
 "factor_pair_block (6,9)=[((6,9),(2,3)),((6,9),(4,6))]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_block_7_8:
 "factor_pair_block (7,8)=[]"
 by (subst factor_pair_block_bounded) (simp_all add: upt_rec)

lemma factor_pair_list_evaluation:
 "factor_pair_list=[
   ((3,6),(2,4)),((3,9),(2,6)),((3,12),(2,8)),((4,6),(2,3)),((4,8),(2,4)),
   ((4,8),(3,6)),((4,10),(2,5)),((5,10),(2,4)),((5,10),(3,6)),((5,10),(4,8)),
   ((6,8),(3,4)),((6,9),(2,3)),((6,9),(4,6))]"
 by (simp only: factor_pair_list_def small_pair_list_evaluation;
   simp only: list.map concat.simps append.simps factor_block_3_4 factor_block_3_5 factor_block_3_6 factor_block_3_7 factor_block_3_8 factor_block_3_9 factor_block_3_10 factor_block_3_11 factor_block_3_12 factor_block_4_5 factor_block_4_6 factor_block_4_7 factor_block_4_8 factor_block_4_9 factor_block_4_10 factor_block_4_11 factor_block_5_6 factor_block_5_7 factor_block_5_8 factor_block_5_9 factor_block_5_10 factor_block_6_7 factor_block_6_8 factor_block_6_9 factor_block_7_8)

lemma ggvSmallDegreeFactorPairs_eq:
 "factorPairs={((3,6),(2,4)), ((3,9),(2,6)), ((3,12),(2,8)),
   ((4,6),(2,3)), ((4,8),(2,4)), ((4,8),(3,6)), ((4,10),(2,5)),
   ((5,10),(2,4)), ((5,10),(3,6)), ((5,10),(4,8)),
   ((6,8),(3,4)), ((6,9),(2,3)), ((6,9),(4,6))}"
 by (simp only: factorPairs_def factor_pair_list_evaluation; simp)

definition small_degree_candidate_block :: "((nat\<times>nat)\<times>(nat\<times>nat)) \<Rightarrow> (((nat\<times>nat)\<times>(nat\<times>nat))\<times>(nat\<times>nat)) list" where
 "small_degree_candidate_block q=filter (\<lambda>p.
   let u=fst(fst(fst p)); v=snd(fst(fst p)); f1=fst(snd(fst p)); f2=snd(snd(fst p));
     r=fst(snd p); s=snd(snd p); d=gcd (f1-1) (f2-1);
     rho=(f2-1) div d; t=(f1-1) div d
   in s<r \<and> r<u \<and> rho*u+t*s=rho*r+t*v)
   [(q,(r,s)). r\<leftarrow>[0..<16], s\<leftarrow>[0..<16]]"
definition small_degree_candidate_list :: "(((nat\<times>nat)\<times>(nat\<times>nat))\<times>(nat\<times>nat)) list" where
 "small_degree_candidate_list=concat(map small_degree_candidate_block factor_pair_list)"
definition ggvSmallDegreeCandidates :: "(((nat\<times>nat)\<times>(nat\<times>nat))\<times>(nat\<times>nat)) set" where
 "ggvSmallDegreeCandidates=set small_degree_candidate_list"

lemma small_degree_candidate_block_bounded:
  "u \<le> 16 \<Longrightarrow> small_degree_candidate_block ((u,v),(f1,f2)) =
    (let d = gcd (f1-1) (f2-1); rho = (f2-1) div d; t = (f1-1) div d
     in filter (\<lambda>p. let r=fst(snd p); s=snd(snd p) in rho*u+t*s=rho*r+t*v)
          [(((u,v),(f1,f2)),(r,s)). r\<leftarrow>[0..<u], s\<leftarrow>[0..<r]])"
proof -
  assume u16: "u \<le> 16"
  let ?d = "gcd (f1-1) (f2-1)"
  let ?rho = "(f2-1) div ?d"
  let ?t = "(f1-1) div ?d"
  let ?P = "\<lambda>p::((nat\<times>nat)\<times>(nat\<times>nat))\<times>(nat\<times>nat).
    let u=fst(fst(fst p)); v=snd(fst(fst p)); f1=fst(snd(fst p)); f2=snd(snd(fst p));
      r=fst(snd p); s=snd(snd p); d=gcd (f1-1) (f2-1);
      rho=(f2-1) div d; t=(f1-1) div d
    in s<r \<and> r<u \<and> rho*u+t*s=rho*r+t*v"
  have r_split: "[0..<16] = [0..<u] @ [u..<16]"
    using small_degree_upt_split_le[OF _ u16, of 0] by simp
  have z2: "concat (map (\<lambda>r. filter ?P (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<16])) [u..<16]) = []"
    by (auto simp: Let_def filter_empty_conv)
  have inner: "r < u \<Longrightarrow>
    filter ?P (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<16]) =
    filter (\<lambda>p. let r=fst(snd p); s=snd(snd p) in ?rho*u+?t*s=?rho*r+?t*v)
      (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<r])" for r
  proof -
    assume ru: "r < u"
    have s_split: "[0..<16] = [0..<r] @ [r..<16]"
      using small_degree_upt_split_le[of 0 r 16] u16 ru by simp
    have hi: "filter ?P (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [r..<16]) = []"
      by (auto simp: Let_def filter_empty_conv)
    have lo: "filter ?P (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<r]) =
      filter (\<lambda>p. let r=fst(snd p); s=snd(snd p) in ?rho*u+?t*s=?rho*r+?t*v)
        (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<r])"
      using ru by (auto simp: Let_def intro!: filter_cong)
    show ?thesis by (subst s_split) (simp only: map_append filter_append hi lo append_Nil2)
  qed
  have "small_degree_candidate_block ((u,v),(f1,f2)) =
    concat (map (\<lambda>r. filter ?P (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<16])) [0..<16])"
    by (simp only: small_degree_candidate_block_def filter_concat map_map comp_def)
  also have "... = concat (map (\<lambda>r. filter ?P (map (\<lambda>s. (((u,v),(f1,f2)),(r,s))) [0..<16])) [0..<u])"
    by (subst (2) r_split) (simp only: map_append concat_append z2 append_Nil2)
  also have "... = (let d = gcd (f1-1) (f2-1); rho = (f2-1) div d; t = (f1-1) div d
    in filter (\<lambda>p. let r=fst(snd p); s=snd(snd p) in rho*u+t*s=rho*r+t*v)
         [(((u,v),(f1,f2)),(r,s)). r\<leftarrow>[0..<u], s\<leftarrow>[0..<r]])"
    by (simp only: Let_def filter_concat map_map comp_def,
      intro arg_cong[of _ _ concat] map_cong refl, rule inner[unfolded Let_def], simp)
  finally show ?thesis .
qed

lemma candidate_block_0:
 "small_degree_candidate_block ((3,6),(2,4))=[(((3,6),(2,4)),(1,0))]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_1:
 "small_degree_candidate_block ((3,9),(2,6))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_2:
 "small_degree_candidate_block ((3,12),(2,8))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_3:
 "small_degree_candidate_block ((4,6),(2,3))=[(((4,6),(2,3)),(1,0))]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_4:
 "small_degree_candidate_block ((4,8),(2,4))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_5:
 "small_degree_candidate_block ((4,8),(3,6))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_6:
 "small_degree_candidate_block ((4,10),(2,5))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_7:
 "small_degree_candidate_block ((5,10),(2,4))=[(((5,10),(2,4)),(2,1))]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_8:
 "small_degree_candidate_block ((5,10),(3,6))=[(((5,10),(3,6)),(1,0))]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_9:
 "small_degree_candidate_block ((5,10),(4,8))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_10:
 "small_degree_candidate_block ((6,8),(3,4))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_11:
 "small_degree_candidate_block ((6,9),(2,3))=[(((6,9),(2,3)),(2,1))]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma candidate_block_12:
 "small_degree_candidate_block ((6,9),(4,6))=[]"
 by (subst small_degree_candidate_block_bounded) (simp_all add: gcd_non_0_nat upt_rec)

lemma ggvSmallDegreeCandidates_eq:
 "ggvSmallDegreeCandidates={(((3,6),(2,4)),(1,0)), (((4,6),(2,3)),(1,0)),
   (((5,10),(2,4)),(2,1)), (((5,10),(3,6)),(1,0)), (((6,9),(2,3)),(2,1))}"
 by (simp only: ggvSmallDegreeCandidates_def small_degree_candidate_list_def
     factor_pair_list_evaluation;
   simp only: list.map concat.simps append.simps candidate_block_0 candidate_block_1 candidate_block_2 candidate_block_3 candidate_block_4 candidate_block_5 candidate_block_6 candidate_block_7 candidate_block_8 candidate_block_9 candidate_block_10 candidate_block_11 candidate_block_12; simp)

lemma ggvSmallDegreeCandidates_forbidden_corner:
 fixes p :: "((nat\<times>nat)\<times>(nat\<times>nat))\<times>(nat\<times>nat)"
 assumes member: "p\<in>ggvSmallDegreeCandidates"
 shows "let v=snd(fst(fst p)); f1=fst(snd(fst p)); f2=snd(snd(fst p));
   r=fst(snd p); s=snd(snd p); d=gcd (f1-1) (f2-1);
   rho=(f2-1) div d; t=(f1-1) div d
   in d=1 \<and> 0<rho \<and> (\<exists>h::nat. 2\<le>h \<and> s\<le>h \<and>
     v=s+rho*h \<and> rho*r+(h-s)*t=rho*h-1)"
proof -
 have cases: "p=(((3,6),(2,4)),(1,0)) \<or> p=(((4,6),(2,3)),(1,0)) \<or>
   p=(((5,10),(2,4)),(2,1)) \<or> p=(((5,10),(3,6)),(1,0)) \<or>
   p=(((6,9),(2,3)),(2,1))"
   using member by (simp only: ggvSmallDegreeCandidates_eq; auto)
 from cases show ?thesis
 proof (elim disjE)
   assume "p=(((3,6),(2,4)),(1,0))"
   then show ?thesis by (simp add: gcd_non_0_nat; intro exI[of _ 2]; simp)
 next
   assume "p=(((4,6),(2,3)),(1,0))"
   then show ?thesis by (simp add: gcd_non_0_nat; intro exI[of _ 3]; simp)
 next
   assume "p=(((5,10),(2,4)),(2,1))"
   then show ?thesis by (simp add: gcd_non_0_nat; intro exI[of _ 3]; simp)
 next
   assume "p=(((5,10),(3,6)),(1,0))"
   then show ?thesis by (simp add: gcd_non_0_nat; intro exI[of _ 2]; simp)
 next
   assume "p=(((6,9),(2,3)),(2,1))"
   then show ?thesis by (simp add: gcd_non_0_nat; intro exI[of _ 4]; simp)
 qed
qed

section \<open>Small Degree Direction Arithmetic\<close>

lemma gcd_normalized_direction_companion_weight:
 fixes f1 f2 :: nat
 assumes first: "0<f1" and second: "0<f2"
 shows "let d=gcd (f1-1) (f2-1); rho=(f2-1) div d; k=(f1-1) div d
   in rho*f1+k=k*f2+rho"
proof -
 let ?d = "gcd (f1-1) (f2-1)"
 let ?rho = "(f2-1) div ?d"
 let ?k = "(f1-1) div ?d"
 have a: "?k*?d=f1-1" by (rule dvd_div_mult_self[OF gcd_dvd1])
 have b: "?rho*?d=f2-1" by (rule dvd_div_mult_self[OF gcd_dvd2])
 have cross: "?rho*(f1-1)=?k*(f2-1)"
 proof -
   have "?rho*(f1-1)=?rho*(?k*?d)" by (rule arg_cong[OF a[symmetric]])
   also have "...=?k*(?rho*?d)" by (simp only: mult.assoc mult.left_commute mult.commute)
   also have "...=?k*(f2-1)" by (simp only: b)
   finally show ?thesis .
 qed
 have f1_eq: "f1=(f1-1)+1" using first by arith
 have f2_eq: "f2=(f2-1)+1" using second by arith
 have expand_first: "?rho*f1=?rho*(f1-1)+?rho"
 proof -
   have "?rho*f1=?rho*((f1-1)+1)" by (rule arg_cong[OF f1_eq])
   then show ?thesis by (simp add: algebra_simps)
 qed
 have expand_second: "?k*f2=?k*(f2-1)+?k"
 proof -
   have "?k*f2=?k*((f2-1)+1)" by (rule arg_cong[OF f2_eq])
   then show ?thesis by (simp add: algebra_simps)
 qed
 show ?thesis by (simp only: Let_def expand_first expand_second cross; arith)
qed

lemma gcd_normalized_direction_strict:
 fixes u v f1 f2 :: nat
 assumes main: "u<v" and first: "2\<le>f1"
   and proportional: "f1*v=f2*u"
 shows "let d=gcd (f1-1) (f2-1)
   in 0<(f1-1) div d \<and> (f1-1) div d<(f2-1) div d"
proof -
 have f1_positive: "0<f1" using first by arith
 have f2_greater: "f1<f2"
 proof (rule ccontr)
   assume "\<not>f1<f2"
   then have le: "f2\<le>f1" by arith
   have strict: "f1*u<f1*v" using main f1_positive by simp
   have bound: "f2*u\<le>f1*u" by (rule mult_right_mono[OF le]) simp
   show False using strict bound proportional by arith
 qed
 let ?d = "gcd (f1-1) (f2-1)"
 let ?k = "(f1-1) div ?d"
 let ?rho = "(f2-1) div ?d"
 have first_difference_nonzero: "f1-1\<noteq>0" using first by arith
 have d_positive: "0<?d" using first_difference_nonzero by simp
 have a: "?k*?d=f1-1" by (rule dvd_div_mult_self[OF gcd_dvd1])
 have b: "?rho*?d=f2-1" by (rule dvd_div_mult_self[OF gcd_dvd2])
 have first_positive: "0<f1-1" using first by arith
 have k_positive: "0<?k"
 proof (rule ccontr)
   assume "\<not>0<?k"
   then have k_zero: "?k=0" by arith
   have "f1-1=0" using a by (simp only: k_zero mult_zero_left)
   then show False using first_positive by arith
 qed
 have difference: "f1-1<f2-1" using f2_greater first by arith
 have product_strict: "?k*?d<?rho*?d" by (simp only: a b; rule difference)
 have strict: "?k<?rho" using product_strict
   by (simp only: mult_less_cancel2; blast)
 show ?thesis by (simp only: Let_def; intro conjI k_positive strict)
qed

section \<open>Small Degree Companion Properness\<close>

lemma companion_endpoint_proper_of_weight:
 fixes rho sigma u v r t f1 f2 :: int
 assumes rho: "0<rho" and sigma: "sigma<0" and sum: "0<rho+sigma"
   and u: "0<u" and t: "0\<le>t" and crossing: "t<r"
   and line: "rho*u+sigma*v=rho*r+sigma*t"
   and companion: "rho*f1+sigma*f2=rho+sigma"
   and proportional: "f1*v=f2*u"
 shows "f1<u"
proof -
 have gap: "1\<le>r-t" using crossing by arith
 have first: "rho\<le>rho*(r-t)" using mult_left_mono[OF gap, of rho] rho by simp
 have rest: "0\<le>(rho+sigma)*t" by (rule mult_nonneg_nonneg) (use sum t in auto)
 have expanded: "rho*r+sigma*t=rho*(r-t)+(rho+sigma)*t"
   by (simp add: algebra_simps)
 have weight_above: "rho+sigma<rho*u+sigma*v"
   using first rest sigma by (simp only: line expanded; arith)
 have cross: "u*f2=f1*v" using proportional by (simp only: mult.commute)
 have identity: "u*(rho+sigma)=f1*(rho*u+sigma*v)"
 proof -
   have "u*(rho+sigma)=u*(rho*f1+sigma*f2)" by (rule arg_cong[OF companion[symmetric]])
   also have "...=rho*(u*f1)+sigma*(u*f2)" by (simp add: algebra_simps)
   also have "...=rho*(u*f1)+sigma*(f1*v)" by (rule arg_cong[OF cross])
   also have "...=f1*(rho*u+sigma*v)" by (simp add: algebra_simps)
   finally show ?thesis .
 qed
 show ?thesis
 proof (rule ccontr)
   assume "\<not>f1<u"
   then have larger: "u\<le>f1" by arith
   have positive_weight: "0<rho*u+sigma*v" using weight_above sum by arith
   have strict: "u*(rho+sigma)<u*(rho*u+sigma*v)"
     by (rule mult_strict_left_mono[OF weight_above u])
   have weak: "u*(rho*u+sigma*v)\<le>f1*(rho*u+sigma*v)"
     by (rule mult_right_mono[OF larger]) (use positive_weight in auto)
   show False using identity strict weak by arith
 qed
qed

lemma companion_endpoint_both_proper_of_weight:
 fixes rho sigma u v r t f1 f2 :: int
 assumes rho: "0<rho" and sigma: "sigma<0" and sum: "0<rho+sigma"
   and u: "0<u" and v: "0<v" and t: "0\<le>t" and crossing: "t<r"
   and line: "rho*u+sigma*v=rho*r+sigma*t"
   and companion: "rho*f1+sigma*f2=rho+sigma"
   and proportional: "f1*v=f2*u"
 shows "f1<u\<and>f2<v"
proof -
 have first: "f1<u"
   by (rule companion_endpoint_proper_of_weight[OF rho sigma sum u t crossing line companion proportional])
 have second: "f2<v"
 proof (rule ccontr)
   assume "\<not>f2<v"
   then have larger: "v\<le>f2" by arith
   have strict: "f1*v<u*v" by (rule mult_strict_right_mono[OF first v])
   have weak: "u*v\<le>u*f2" by (rule mult_left_mono[OF larger]) (use u in auto)
   show False using strict weak proportional by (simp only: mult.commute; arith)
 qed
 show ?thesis using first second by blast
qed

lemma companion_endpoint_both_proper_nat:
 fixes rho k u v r s f1 f2 :: nat
 assumes k: "0<k" and direction: "k<rho" and u: "0<u" and v: "0<v"
   and crossing: "s<r"
   and line: "rho*u+k*s=rho*r+k*v"
   and companion: "rho*f1+k=k*f2+rho"
   and proportional: "f1*v=f2*u"
 shows "f1<u\<and>f2<v"
proof -
 have rhoZ: "0<int rho" using k direction by arith
 have sigmaZ: "-int k<0" using k by simp
 have sumZ: "0<int rho-int k" using direction by simp
 have uZ: "0<int u" using u by simp
 have vZ: "0<int v" using v by simp
 have crossingZ: "int s<int r" using crossing by simp
 have line_cast: "int rho*int u+int k*int s=int rho*int r+int k*int v"
   using arg_cong[OF line, of int] by (simp only: of_nat_add of_nat_mult)
 have lineZ: "int rho*int u+(-int k)*int v=int rho*int r+(-int k)*int s"
   using line_cast by (simp only: mult_minus_left; arith)
 have companion_cast: "int rho*int f1+int k=int k*int f2+int rho"
   using arg_cong[OF companion, of int] by (simp only: of_nat_add of_nat_mult)
 have companionZ: "int rho*int f1+(-int k)*int f2=int rho+(-int k)"
   using companion_cast by (simp only: mult_minus_left; arith)
 have proportionalZ: "int f1*int v=int f2*int u"
   using arg_cong[OF proportional, of int] by (simp only: of_nat_mult)
 have proper: "int f1<int u\<and>int f2<int v"
   by (rule companion_endpoint_both_proper_of_weight[OF rhoZ sigmaZ _ uZ vZ _ crossingZ
      lineZ companionZ proportionalZ]) (use sumZ in auto)
 show ?thesis using proper by simp
qed

section \<open>Small Degree Coordinate Adapter\<close>

lemma small_degree_candidate_membership:
 "(((u,v),(f1,f2)),(r,s))\<in>ggvSmallDegreeCandidates \<longleftrightarrow>
   ((u,v),(f1,f2))\<in>factorPairs \<and> r<16 \<and> s<16 \<and> s<r \<and> r<u \<and>
   (let d=gcd (f1-1) (f2-1); rho=(f2-1) div d; t=(f1-1) div d
     in rho*u+t*s=rho*r+t*v)"
proof -
 have block: "((q,(r,s))\<in>set(small_degree_candidate_block p)) \<longleftrightarrow>
   q=p \<and> r<16 \<and> s<16 \<and> s<r \<and> r<fst(fst p) \<and>
   (let d=gcd (fst(snd p)-1) (snd(snd p)-1);
      rho=(snd(snd p)-1) div d; t=(fst(snd p)-1) div d
    in rho*fst(fst p)+t*s=rho*r+t*snd(fst p))" for p q r s
   unfolding small_degree_candidate_block_def
   by (simp only: set_filter set_concat_map_membership set_map set_upt)
      (auto simp: mem_Collect_eq UN_iff image_iff atLeastLessThan_iff
        fst_conv snd_conv case_prod_conv Let_def)
 show ?thesis
   unfolding ggvSmallDegreeCandidates_def small_degree_candidate_list_def factorPairs_def
   by (simp only: set_concat_map_membership)
      (auto simp only: UN_iff image_iff block fst_conv snd_conv)
qed

lemma ggv_small_degree_coordinates_forbidden_corner:
 fixes u v f1 f2 r s :: nat
 assumes main: "u<v" and degree: "u+v\<le>15" and first: "2\<le>f1"
   and proportional: "f1*v=f2*u" and crossing: "s<r" and predecessor: "r<u"
   and weight: "let d=gcd (f1-1) (f2-1); rho=(f2-1) div d; t=(f1-1) div d
     in rho*u+t*s=rho*r+t*v"
 shows "let d=gcd (f1-1) (f2-1); rho=(f2-1) div d; t=(f1-1) div d
   in d=1 \<and> 0<rho \<and> (\<exists>h::nat. 2\<le>h \<and> s\<le>h \<and>
     v=s+rho*h \<and> rho*r+(h-s)*t=rho*h-1)"
proof -
 have u_positive: "0<u" using predecessor by arith
 have v_positive: "0<v" using main u_positive by arith
 have first_positive: "0<f1" using first by arith
 have product_positive: "0<f1*v" using first_positive v_positive by simp
 have second_positive: "0<f2" using product_positive proportional
   by (auto simp: zero_less_mult_iff)
 let ?d = "gcd (f1-1) (f2-1)"
 let ?rho = "(f2-1) div ?d"
 let ?k = "(f1-1) div ?d"
 have companion: "?rho*f1+?k=?k*f2+?rho"
   using gcd_normalized_direction_companion_weight[OF first_positive second_positive]
   by (simp only: Let_def)
 have direction: "0<?k\<and>?k<?rho"
   using gcd_normalized_direction_strict[OF main first proportional]
   by (simp only: Let_def)
 have line: "?rho*u+?k*s=?rho*r+?k*v" using weight by (simp only: Let_def)
 have proper: "f1<u\<and>f2<v"
   by (rule companion_endpoint_both_proper_nat[OF conjunct1[OF direction]
     conjunct2[OF direction] u_positive v_positive crossing line companion proportional])
 have main_lower: "2<u" using first proper by arith
 have bounds: "u<16\<and>v<16\<and>f1<16\<and>f2<16\<and>r<16\<and>s<16"
   using degree main proper predecessor crossing by arith
 have factors: "((u,v),(f1,f2))\<in>factorPairs"
   by (simp only: factorPairs_membership smallPairs_membership fst_conv snd_conv;
     use main_lower main degree first proper proportional bounds in auto)
 have member: "(((u,v),(f1,f2)),(r,s))\<in>ggvSmallDegreeCandidates"
   by (simp only: small_degree_candidate_membership;
     use factors bounds crossing predecessor weight in auto)
 show ?thesis using ggvSmallDegreeCandidates_forbidden_corner[OF member]
   by (auto simp: fst_conv snd_conv Let_def)
qed

end
