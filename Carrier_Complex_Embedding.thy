theory Carrier_Complex_Embedding
  imports Carrier_Weyl_Descent "HOL.Rat" Carrier_Algebraic_Extension
    Typed_Field_Base_Change
begin

text \<open>Compatible carrier chains, fraction-field and transcendental embeddings, countable
complex embedding, and mass-six reduction to the complex field.\<close>

section \<open>Carrier Embedding Chain\<close>

definition carrier_chain_map :: "(nat\<Rightarrow>'k set)\<Rightarrow>(nat\<Rightarrow>'k\<Rightarrow>'l::zero)\<Rightarrow>'k\<Rightarrow>'l" where
 "carrier_chain_map S F x=(if x\<in>(\<Union>n. S n) then F(LEAST n. x\<in>S n)x else 0)"
locale compatible_carrier_chain =
 fixes S :: "nat\<Rightarrow>'k::field set" and F :: "nat\<Rightarrow>'k\<Rightarrow>'l::field"
 assumes increasing: "S n\<subseteq>S(Suc n)"
 and embeddings: "dixmier_carrier_field_embedding (S n) (F n)"
 and successor_agreement: "x\<in>S n \<Longrightarrow> F(Suc n)x=F n x"
begin
lemma chain_nested: "n\<le>m \<Longrightarrow> S n\<subseteq>S m"
 by (rule lift_Suc_mono_le[where f=S, OF increasing])
lemma chain_agreement:
 assumes le: "n\<le>m" and xn: "x\<in>S n"
 shows "F m x=F n x"
 using le xn
proof (induction m arbitrary: n)
 case 0 then show ?case by simp
next
 case (Suc m)
 show ?case
 proof (cases "n=Suc m")
  case True then show ?thesis by simp
 next
  case False
  have nm: "n\<le>m" using Suc.prems(1) False by arith
  have xm: "x\<in>S m" using chain_nested[OF nm] Suc.prems(2) by auto
  show ?thesis using successor_agreement[OF xm] Suc.IH[OF nm Suc.prems(2)] by simp
 qed
qed
lemma chain_map_on_stage:
 assumes xn: "x\<in>S n"
 shows "carrier_chain_map S F x=F n x"
proof -
 have member: "x\<in>(\<Union>n. S n)" using xn by auto
 have least: "x\<in>S(LEAST m. x\<in>S m)" by (rule LeastI_ex) (use xn in auto)
 have le: "(LEAST m. x\<in>S m)\<le>n" by (rule Least_le[where P="\<lambda>m. x\<in>S m" and k=n, OF xn])
 show ?thesis unfolding carrier_chain_map_def using member chain_agreement[OF le least] by simp
qed
lemma stage_zero: "0\<in>S n"
 by (rule dixmier_carrier_field_embedding.E_zero[OF embeddings])
lemma stage_one: "1\<in>S n"
 by (rule dixmier_carrier_field_embedding.E_one[OF embeddings])
lemma stage_neg: "x\<in>S n \<Longrightarrow> -x\<in>S n"
 by (rule dixmier_carrier_field_embedding.E_neg[OF embeddings])
lemma stage_inverse: "x\<in>S n \<Longrightarrow> inverse x\<in>S n"
 by (rule dixmier_carrier_field_embedding.E_inverse[OF embeddings])
lemma stage_add: "x\<in>S n \<Longrightarrow> y\<in>S n \<Longrightarrow> x+y\<in>S n"
 by (rule dixmier_carrier_field_embedding.E_add[OF embeddings])
lemma stage_mult: "x\<in>S n \<Longrightarrow> y\<in>S n \<Longrightarrow> x*y\<in>S n"
 by (rule dixmier_carrier_field_embedding.E_mult[OF embeddings])
lemma chain_common_stage:
 assumes xu: "x\<in>(\<Union>n. S n)" and yu: "y\<in>(\<Union>n. S n)"
 obtains n where "x\<in>S n" "y\<in>S n"
proof -
 obtain i where xi: "x\<in>S i" using xu by auto
 obtain j where yj: "y\<in>S j" using yu by auto
 have x: "x\<in>S(max i j)" using xi chain_nested[of i "max i j"] by auto
 have y: "y\<in>S(max i j)" using yj chain_nested[of j "max i j"] by auto
 show thesis by (rule that[OF x y])
qed
lemma chain_union_closed: "division_subring_on (\<Union>n. S n)"
proof -
 let ?U="\<Union>n. S n"
 have zero: "0\<in>?U" and one: "1\<in>?U" using stage_zero[of 0] stage_one[of 0] by auto
 have neg: "-x\<in>?U" if xu: "x\<in>?U" for x
 proof -
  obtain n where xn: "x\<in>S n" using xu by auto
  show ?thesis using stage_neg[OF xn] by auto
 qed
 have inv: "inverse x\<in>?U" if xu: "x\<in>?U" for x
 proof -
  obtain n where xn: "x\<in>S n" using xu by auto
  show ?thesis using stage_inverse[OF xn] by auto
 qed
 have ops: "x+y\<in>?U \<and> x*y\<in>?U" if xu: "x\<in>?U" and yu: "y\<in>?U" for x y
 proof -
  obtain n where xn: "x\<in>S n" and yn: "y\<in>S n" by (rule chain_common_stage[OF xu yu])
  show ?thesis using stage_add[OF xn yn] stage_mult[OF xn yn] by auto
 qed
 show ?thesis unfolding division_subring_on_def
 proof (intro conjI)
  show "0\<in>?U" by fact
  show "1\<in>?U" by fact
  show "\<forall>x\<in>?U. -x\<in>?U" by (intro ballI; rule neg; assumption)
  show "\<forall>x\<in>?U. inverse x\<in>?U" by (intro ballI; rule inv; assumption)
  show "\<forall>x\<in>?U. \<forall>y\<in>?U. x+y\<in>?U \<and> x*y\<in>?U" by (intro ballI; rule ops; assumption+)
 qed
qed
lemma chain_union_embedding:
 "dixmier_carrier_field_embedding (\<Union>n. S n) (carrier_chain_map S F)"
proof
 show "division_subring_on (\<Union>n. S n)" by (rule chain_union_closed)
 show "carrier_chain_map S F 1=1"
   using chain_map_on_stage[OF stage_one[of 0]]
     dixmier_carrier_field_embedding.map_one[OF embeddings[of 0]]
     by simp
next
 fix x y assume xu: "x\<in>(\<Union>n. S n)" and yu: "y\<in>(\<Union>n. S n)"
 obtain n where xn: "x\<in>S n" and yn: "y\<in>S n" by (rule chain_common_stage[OF xu yu])
 show "carrier_chain_map S F (x+y)=carrier_chain_map S F x+carrier_chain_map S F y"
  by (simp only: chain_map_on_stage[OF stage_add[OF xn yn]] chain_map_on_stage[OF xn]
      chain_map_on_stage[OF yn] dixmier_carrier_field_embedding.map_add_on[OF embeddings xn yn])
next
 fix x y assume xu: "x\<in>(\<Union>n. S n)" and yu: "y\<in>(\<Union>n. S n)"
 obtain n where xn: "x\<in>S n" and yn: "y\<in>S n" by (rule chain_common_stage[OF xu yu])
 show "carrier_chain_map S F (x*y)=carrier_chain_map S F x*carrier_chain_map S F y"
  by (simp only: chain_map_on_stage[OF stage_mult[OF xn yn]] chain_map_on_stage[OF xn]
      chain_map_on_stage[OF yn] dixmier_carrier_field_embedding.map_mult_on[OF embeddings xn yn])
next
 show "inj_on (carrier_chain_map S F) (\<Union>n. S n)"
 proof (rule inj_onI)
  fix x y assume xu: "x\<in>(\<Union>n. S n)" and yu: "y\<in>(\<Union>n. S n)" and eq: "carrier_chain_map S F x=carrier_chain_map S F y"
  obtain n where xn: "x\<in>S n" and yn: "y\<in>S n" by (rule chain_common_stage[OF xu yu])
  have e: "F n x=F n y" using eq by (simp only: chain_map_on_stage[OF xn] chain_map_on_stage[OF yn])
  show "x=y"
    by (rule inj_onD[OF dixmier_carrier_field_embedding.injective_on[OF embeddings] e xn yn])
 qed
qed
lemma chain_map_outside:
 "x\<notin>(\<Union>n. S n) \<Longrightarrow> carrier_chain_map S F x=0"
 by (simp add: carrier_chain_map_def)
end

section \<open>Carrier Fraction Embedding\<close>

text \<open>A fraction carrier is a set of values in the existing ambient field.
The input carrier is only a subring, and need not be closed under inverse.\<close>

definition unital_subring_on :: "'k::field set \<Rightarrow> bool" where
  "unital_subring_on A \<longleftrightarrow>
    0 \<in> A \<and> 1 \<in> A \<and>
    (\<forall>a\<in>A. -a \<in> A) \<and>
    (\<forall>a\<in>A. \<forall>b\<in>A. a+b \<in> A \<and> a*b \<in> A)"

definition fraction_carrier :: "'k::field set \<Rightarrow> 'k set" where
  "fraction_carrier A = {x. \<exists>a\<in>A. \<exists>b\<in>A. b \<noteq> 0 \<and> x=a/b}"

lemma fraction_carrierI:
  "a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> b \<noteq> 0 \<Longrightarrow> a/b \<in> fraction_carrier A"
  unfolding fraction_carrier_def by blast

lemma fraction_carrierE:
  assumes "x \<in> fraction_carrier A"
  obtains a b where "a \<in> A" "b \<in> A" "b \<noteq> 0" "x=a/b"
  using assms unfolding fraction_carrier_def by blast

locale dixmier_unital_subring =
  fixes A :: "'k::field set"
  assumes ring_closed: "unital_subring_on A"
begin

lemma A_zero [simp]: "0 \<in> A"
  using ring_closed unfolding unital_subring_on_def by blast
lemma A_one [simp]: "1 \<in> A"
  using ring_closed unfolding unital_subring_on_def by blast
lemma A_neg: "a \<in> A \<Longrightarrow> -a \<in> A"
  using ring_closed unfolding unital_subring_on_def by blast
lemma A_add: "a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> a+b \<in> A"
  using ring_closed unfolding unital_subring_on_def by blast
lemma A_mult: "a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> a*b \<in> A"
  using ring_closed unfolding unital_subring_on_def by blast
lemma A_diff: "a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> a-b \<in> A"
  unfolding diff_conv_add_uminus by (intro A_add A_neg)

lemma fraction_carrier_generator:
  assumes "a \<in> A"
  shows "a \<in> fraction_carrier A"
proof -
  have "a/1 \<in> fraction_carrier A"
    by (rule fraction_carrierI[OF assms A_one]) simp
  then show ?thesis by simp
qed
lemma fraction_carrier_contains: "A \<subseteq> fraction_carrier A"
  using fraction_carrier_generator by blast
lemma fraction_carrier_zero [simp]: "0 \<in> fraction_carrier A"
  by (rule fraction_carrier_generator[OF A_zero])
lemma fraction_carrier_one [simp]: "1 \<in> fraction_carrier A"
  by (rule fraction_carrier_generator[OF A_one])

lemma fraction_carrier_neg:
  assumes "x \<in> fraction_carrier A"
  shows "-x \<in> fraction_carrier A"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and nz: "b \<noteq> 0" and x: "x=a/b"
    using assms by (rule fraction_carrierE)
  have "(-a)/b \<in> fraction_carrier A"
    by (rule fraction_carrierI[OF A_neg[OF a] b nz])
  then show ?thesis by (simp add: x)
qed

lemma fraction_carrier_inverse:
  assumes "x \<in> fraction_carrier A"
  shows "inverse x \<in> fraction_carrier A"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and nz: "b \<noteq> 0" and x: "x=a/b"
    using assms by (rule fraction_carrierE)
  show ?thesis
  proof (cases "a=0")
    case True then show ?thesis by (simp add: x)
  next
    case False
    have "b/a \<in> fraction_carrier A"
      by (rule fraction_carrierI[OF b a False])
    then show ?thesis by (simp add: x)
  qed
qed

lemma fraction_carrier_add:
  assumes "x \<in> fraction_carrier A" "y \<in> fraction_carrier A"
  shows "x+y \<in> fraction_carrier A"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and x: "x=a/b"
    using assms(1) by (rule fraction_carrierE)
  obtain c d where c: "c \<in> A" and d: "d \<in> A" and dnz: "d \<noteq> 0" and y: "y=c/d"
    using assms(2) by (rule fraction_carrierE)
  have numerator: "a*d+c*b \<in> A"
    by (intro A_add A_mult a b c d)
  have denominator: "b*d \<in> A" by (rule A_mult[OF b d])
  have nonzero: "b*d \<noteq> 0" using bnz dnz by simp
  have "(a*d+c*b)/(b*d) \<in> fraction_carrier A"
    by (rule fraction_carrierI[OF numerator denominator nonzero])
  then show ?thesis by (simp only: x y add_frac_eq[OF bnz dnz])
qed

lemma fraction_carrier_mult:
  assumes "x \<in> fraction_carrier A" "y \<in> fraction_carrier A"
  shows "x*y \<in> fraction_carrier A"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and x: "x=a/b"
    using assms(1) by (rule fraction_carrierE)
  obtain c d where c: "c \<in> A" and d: "d \<in> A" and dnz: "d \<noteq> 0" and y: "y=c/d"
    using assms(2) by (rule fraction_carrierE)
  have numerator: "a*c \<in> A" by (rule A_mult[OF a c])
  have denominator: "b*d \<in> A" by (rule A_mult[OF b d])
  have nonzero: "b*d \<noteq> 0" using bnz dnz by simp
  have "(a*c)/(b*d) \<in> fraction_carrier A"
    by (rule fraction_carrierI[OF numerator denominator nonzero])
  then show ?thesis by (simp add: x y divide_inverse ac_simps)
qed

lemma fraction_carrier_is_division_subring:
  "division_subring_on (fraction_carrier A)"
  unfolding division_subring_on_def
  by (auto intro: fraction_carrier_neg fraction_carrier_inverse
      fraction_carrier_add fraction_carrier_mult)

lemma fraction_carrier_eq_division_closure:
  "fraction_carrier A = division_closure A"
proof (rule subset_antisym)
  show "fraction_carrier A \<subseteq> division_closure A"
  proof
    fix x assume "x \<in> fraction_carrier A"
    then obtain a b where a: "a \<in> A" and b: "b \<in> A" and x: "x=a/b"
      by (rule fraction_carrierE)
    have "a \<in> division_closure A" by (rule division_closure_generator[OF a])
    moreover have "inverse b \<in> division_closure A"
      by (rule division_closure_inverse[OF division_closure_generator[OF b]])
    ultimately show "x \<in> division_closure A"
      unfolding x divide_inverse by (rule division_closure_mult)
  qed
  show "division_closure A \<subseteq> fraction_carrier A"
    by (rule division_closure_least[OF fraction_carrier_is_division_subring fraction_carrier_contains])
qed

end

locale dixmier_carrier_ring_embedding = dixmier_unital_subring A
  for A :: "'k::field set" +
  fixes h :: "'k \<Rightarrow> 'l::field"
  assumes map_one: "h 1 = 1"
    and map_add_on: "a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> h (a+b) = h a+h b"
    and map_mult_on: "a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> h (a*b) = h a*h b"
    and injective_on: "inj_on h A"
begin

lemma map_zero [simp]: "h 0 = 0"
proof -
  have "h 0 + 0 = h 0 + h 0" using map_add_on[OF A_zero A_zero] by simp
  then show ?thesis by (simp only: add_left_cancel)
qed
lemma map_eq_zero_on:
  assumes a: "a \<in> A"
  shows "h a = 0 \<longleftrightarrow> a=0"
proof
  assume "h a=0"
  then have eq: "h a=h 0" by simp
  show "a=0" by (rule inj_onD[OF injective_on eq a A_zero])
next
  assume "a=0"
  then show "h a=0" by simp
qed
lemma map_neg_on:
  assumes a: "a \<in> A"
  shows "h (-a) = -h a"
proof -
  have "h a + h (-a) = 0"
    using map_add_on[OF a A_neg[OF a]] by simp
  then show ?thesis by (simp only: add_eq_0_iff)
qed

text \<open>Prove both directions before making any choice of a fraction value.\<close>
lemma mapped_ratio_eq_iff:
  assumes a: "a \<in> A" and b: "b \<in> A" and c: "c \<in> A" and d: "d \<in> A"
    and bnz: "b \<noteq> 0" and dnz: "d \<noteq> 0"
  shows "(h a / h b = h c / h d) \<longleftrightarrow> (a/b=c/d)"
proof -
  have hbnz: "h b \<noteq> 0" using map_eq_zero_on[OF b] bnz by simp
  have hdnz: "h d \<noteq> 0" using map_eq_zero_on[OF d] dnz by simp
  have cross: "(h (a*d)=h (c*b)) \<longleftrightarrow> (a*d=c*b)"
  proof
    assume eq: "h (a*d)=h (c*b)"
    show "a*d=c*b"
      by (rule inj_onD[OF injective_on eq A_mult[OF a d] A_mult[OF c b]])
  next
    assume "a*d=c*b"
    then show "h (a*d)=h (c*b)" by simp
  qed
  have mapped_cross: "(h a*h d=h c*h b) \<longleftrightarrow> (a*d=c*b)"
    using cross by (simp only: map_mult_on[OF a d] map_mult_on[OF c b])
  show ?thesis
    by (simp only: frac_eq_eq[OF hbnz hdnz] frac_eq_eq[OF bnz dnz] mapped_cross)
qed

lemma mapped_ratio_unique:
  assumes "x \<in> fraction_carrier A"
  shows "\<exists>!y. \<exists>a\<in>A. \<exists>b\<in>A. b \<noteq> 0 \<and> x=a/b \<and> y=h a/h b"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and x: "x=a/b"
    using assms by (rule fraction_carrierE)
  show ?thesis
  proof (rule ex1I[of _ "h a/h b"])
    show "\<exists>a'\<in>A. \<exists>b'\<in>A. b' \<noteq> 0 \<and> x=a'/b' \<and> h a/h b=h a'/h b'"
      using a b bnz x by blast
    fix y assume "\<exists>c\<in>A. \<exists>d\<in>A. d \<noteq> 0 \<and> x=c/d \<and> y=h c/h d"
    then obtain c d where c: "c \<in> A" and d: "d \<in> A" and dnz: "d \<noteq> 0"
      and xc: "x=c/d" and y: "y=h c/h d" by blast
    have "h c/h d=h a/h b"
      using mapped_ratio_eq_iff[OF c d a b dnz bnz] x xc by simp
    then show "y=h a/h b" by (simp only: y)
  qed
qed

definition fraction_extension :: "'k \<Rightarrow> 'l" where
  "fraction_extension x = (if x \<in> fraction_carrier A then
    (THE y. \<exists>a\<in>A. \<exists>b\<in>A. b \<noteq> 0 \<and> x=a/b \<and> y=h a/h b) else 0)"

lemma fraction_extension_outside:
  "x \<notin> fraction_carrier A \<Longrightarrow> fraction_extension x=0"
  by (simp add: fraction_extension_def)

lemma fraction_extension_ratio:
  assumes a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0"
  shows "fraction_extension (a/b) = h a/h b"
proof -
  have member: "a/b \<in> fraction_carrier A" by (rule fraction_carrierI[OF a b bnz])
  have chosen_ratio: "(THE y. \<exists>c\<in>A. \<exists>d\<in>A. d \<noteq> 0 \<and> a/b=c/d \<and> y=h c/h d) = h a/h b"
  proof (rule the1_equality[OF mapped_ratio_unique[OF member]])
    show "\<exists>c\<in>A. \<exists>d\<in>A. d \<noteq> 0 \<and> a/b=c/d \<and> h a/h b=h c/h d"
      using a b bnz by blast
  qed
  show ?thesis by (simp only: fraction_extension_def if_P[OF member] chosen_ratio)
qed

lemma fraction_extension_agrees:
  assumes "a \<in> A"
  shows "fraction_extension a=h a"
  using fraction_extension_ratio[OF assms A_one] by (simp add: map_one)

lemma fraction_extension_one: "fraction_extension 1=1"
  using fraction_extension_agrees[OF A_one] map_one by simp

lemma fraction_extension_add:
  assumes "x \<in> fraction_carrier A" "y \<in> fraction_carrier A"
  shows "fraction_extension (x+y)=fraction_extension x+fraction_extension y"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and x: "x=a/b"
    using assms(1) by (rule fraction_carrierE)
  obtain c d where c: "c \<in> A" and d: "d \<in> A" and dnz: "d \<noteq> 0" and y: "y=c/d"
    using assms(2) by (rule fraction_carrierE)
  have ad: "a*d \<in> A" by (rule A_mult[OF a d])
  have cb: "c*b \<in> A" by (rule A_mult[OF c b])
  have numerator: "a*d+c*b \<in> A" by (rule A_add[OF ad cb])
  have denominator: "b*d \<in> A" by (rule A_mult[OF b d])
  have nonzero: "b*d \<noteq> 0" using bnz dnz by simp
  have hbnz: "h b \<noteq> 0" using map_eq_zero_on[OF b] bnz by simp
  have hdnz: "h d \<noteq> 0" using map_eq_zero_on[OF d] dnz by simp
  have "fraction_extension (x+y)=h (a*d+c*b)/h (b*d)"
    unfolding x y add_frac_eq[OF bnz dnz]
    by (rule fraction_extension_ratio[OF numerator denominator nonzero])
  also have "...=(h a*h d+h c*h b)/(h b*h d)"
    by (simp only: map_add_on[OF ad cb] map_mult_on[OF a d]
        map_mult_on[OF c b] map_mult_on[OF b d])
  also have "...=h a/h b+h c/h d"
    by (rule add_frac_eq[OF hbnz hdnz, symmetric])
  also have "...=fraction_extension x+fraction_extension y"
    by (simp only: x y fraction_extension_ratio[OF a b bnz] fraction_extension_ratio[OF c d dnz])
  finally show ?thesis .
qed

lemma fraction_extension_mult:
  assumes "x \<in> fraction_carrier A" "y \<in> fraction_carrier A"
  shows "fraction_extension (x*y)=fraction_extension x*fraction_extension y"
proof -
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and x: "x=a/b"
    using assms(1) by (rule fraction_carrierE)
  obtain c d where c: "c \<in> A" and d: "d \<in> A" and dnz: "d \<noteq> 0" and y: "y=c/d"
    using assms(2) by (rule fraction_carrierE)
  have numerator: "a*c \<in> A" by (rule A_mult[OF a c])
  have denominator: "b*d \<in> A" by (rule A_mult[OF b d])
  have nonzero: "b*d \<noteq> 0" using bnz dnz by simp
  have product: "x*y=(a*c)/(b*d)" by (simp add: x y divide_inverse ac_simps)
  have "fraction_extension (x*y)=h (a*c)/h (b*d)"
    unfolding product by (rule fraction_extension_ratio[OF numerator denominator nonzero])
  also have "...=(h a*h c)/(h b*h d)"
    by (simp only: map_mult_on[OF a c] map_mult_on[OF b d])
  also have "...=(h a/h b)*(h c/h d)" by (simp add: divide_inverse ac_simps)
  also have "...=fraction_extension x*fraction_extension y"
    by (simp only: x y fraction_extension_ratio[OF a b bnz] fraction_extension_ratio[OF c d dnz])
  finally show ?thesis .
qed

lemma fraction_extension_injective:
  "inj_on fraction_extension (fraction_carrier A)"
proof (rule inj_onI)
  fix x y assume xA: "x \<in> fraction_carrier A" and yA: "y \<in> fraction_carrier A"
    and eq: "fraction_extension x=fraction_extension y"
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and x: "x=a/b"
    using xA by (rule fraction_carrierE)
  obtain c d where c: "c \<in> A" and d: "d \<in> A" and dnz: "d \<noteq> 0" and y: "y=c/d"
    using yA by (rule fraction_carrierE)
  have "h a/h b=h c/h d"
    using eq
      by (simp only: x y fraction_extension_ratio[OF a b bnz] fraction_extension_ratio[OF c d dnz])
  then have "a/b=c/d" using mapped_ratio_eq_iff[OF a b c d bnz dnz] by blast
  then show "x=y" by (simp only: x y)
qed

lemma fraction_extension_embedding:
  "dixmier_carrier_field_embedding (fraction_carrier A) fraction_extension"
  by unfold_locales
    (fact fraction_carrier_is_division_subring fraction_extension_one
      fraction_extension_add fraction_extension_mult fraction_extension_injective)+

lemma division_closure_extension_embedding:
  "dixmier_carrier_field_embedding (division_closure A) fraction_extension"
  using fraction_extension_embedding by (simp only: fraction_carrier_eq_division_closure)

theorem exists_fraction_extension:
  "\<exists>g. dixmier_carrier_field_embedding (division_closure A) g \<and>
    (\<forall>a\<in>A. g a=h a) \<and>
    (\<forall>a\<in>A. \<forall>b\<in>A. b \<noteq> 0 \<longrightarrow> g (a/b)=h a/h b) \<and>
    (\<forall>x. x \<notin> division_closure A \<longrightarrow> g x=0)"
  by (intro exI[of _ fraction_extension] conjI division_closure_extension_embedding ballI allI impI)
    (auto intro: fraction_extension_agrees fraction_extension_ratio
      simp: fraction_extension_outside fraction_carrier_eq_division_closure)

lemma fraction_extension_unique_on:
  assumes g: "dixmier_carrier_field_embedding (division_closure A) g"
    and agree: "\<And>a. a \<in> A \<Longrightarrow> g a=h a"
    and x: "x \<in> division_closure A"
  shows "g x=fraction_extension x"
proof -
  interpret g: dixmier_carrier_field_embedding "division_closure A" g by (fact g)
  obtain a b where a: "a \<in> A" and b: "b \<in> A" and bnz: "b \<noteq> 0" and rep: "x=a/b"
    using x unfolding fraction_carrier_eq_division_closure[symmetric] by (rule fraction_carrierE)
  have ac: "a \<in> division_closure A" by (rule division_closure_generator[OF a])
  have bc: "b \<in> division_closure A" by (rule division_closure_generator[OF b])
  have "g (a/b)=g a / g b"
    unfolding divide_inverse
    by (simp only: g.map_mult_on[OF ac g.E_inverse[OF bc]] g.map_inverse_on[OF bc])
  then show ?thesis
    by (simp only: rep agree[OF a] agree[OF b] fraction_extension_ratio[OF a b bnz])
qed

end

text \<open>An unlocalized interface with exactly the stated input assumptions.\<close>
theorem carrier_fraction_embedding_exists:
  fixes A :: "'k::field set" and h :: "'k \<Rightarrow> 'l::field"
  assumes A: "unital_subring_on A"
    and one: "h 1=1"
    and add: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> h (a+b)=h a+h b"
    and mult: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> h (a*b)=h a*h b"
    and inj: "inj_on h A"
  shows "fraction_carrier A=division_closure A \<and>
    (\<exists>g. dixmier_carrier_field_embedding (division_closure A) g \<and>
      (\<forall>a\<in>A. g a=h a) \<and>
      (\<forall>a\<in>A. \<forall>b\<in>A. b \<noteq> 0 \<longrightarrow> g (a/b)=h a/h b) \<and>
      (\<forall>x. x \<notin> division_closure A \<longrightarrow> g x=0))"
proof -
  interpret h: dixmier_carrier_ring_embedding A h
    by unfold_locales (fact A one add mult inj)+
  show ?thesis using h.fraction_carrier_eq_division_closure h.exists_fraction_extension by blast
qed

section \<open>Rational Carrier Seed\<close>

lemma rational_carrier_closed:
 "division_subring_on (range(of_rat::rat\<Rightarrow>'k::field_char_0))"
proof -
 let ?E="range(of_rat::rat\<Rightarrow>'k)"
 have zero: "0\<in>?E" by (rule range_eqI[where x=0]) simp
 have one: "1\<in>?E" by (rule range_eqI[where x=1]) simp
 have neg: "-x\<in>?E" if xm: "x\<in>?E" for x
 proof -
  obtain q where q: "x=of_rat q" by (rule rangeE[OF xm])
  show ?thesis by (rule range_eqI[where x="-q"]) (simp add: q of_rat_minus)
 qed
 have inv: "inverse x\<in>?E" if xm: "x\<in>?E" for x
 proof -
  obtain q where q: "x=of_rat q" by (rule rangeE[OF xm])
  show ?thesis by (rule range_eqI[where x="inverse q"]) (simp add: q of_rat_inverse)
 qed
 have ops: "x+y\<in>?E \<and> x*y\<in>?E" if xm: "x\<in>?E" and ym: "y\<in>?E" for x y
 proof -
  obtain q where q: "x=of_rat q" by (rule rangeE[OF xm])
  obtain r where r: "y=of_rat r" by (rule rangeE[OF ym])
  show ?thesis
  proof
   show "x+y\<in>?E" by (rule range_eqI[where x="q+r"]) (simp add: q r of_rat_add)
   show "x*y\<in>?E" by (rule range_eqI[where x="q*r"]) (simp add: q r of_rat_mult)
  qed
 qed
 show ?thesis unfolding division_subring_on_def using zero one neg inv ops by blast
qed
lemma rational_carrier_countable:
 "countable(range(of_rat::rat\<Rightarrow>'k::field_char_0))"
 by simp

definition rational_seed_map :: "'k::field_char_0\<Rightarrow>complex" where
 "rational_seed_map x=(if x\<in>range(of_rat::rat\<Rightarrow>'k) then of_rat(inv_into UNIV (of_rat::rat\<Rightarrow>'k) x) else 0)"
lemma rational_seed_equation:
 "rational_seed_map(of_rat q::'k::field_char_0)=(of_rat q::complex)"
proof -
 have inj: "inj_on (of_rat::rat\<Rightarrow>'k) UNIV" by (simp add: inj_on_def)
 have inv: "inv_into UNIV (of_rat::rat\<Rightarrow>'k) (of_rat q)=q"
  by (rule inv_into_f_f[OF inj]) simp
 show ?thesis by (simp add: rational_seed_map_def inv)
qed
lemma rational_seed_outside:
 "x\<notin>range(of_rat::rat\<Rightarrow>'k::field_char_0) \<Longrightarrow> rational_seed_map x=0"
 by (simp add: rational_seed_map_def)
lemma rational_seed_embedding:
 "dixmier_carrier_field_embedding (range(of_rat::rat\<Rightarrow>'k::field_char_0)) rational_seed_map"
proof
 show "division_subring_on(range(of_rat::rat\<Rightarrow>'k))" by (rule rational_carrier_closed)
 show "rational_seed_map (1::'k)=1" using rational_seed_equation[where q=1 and 'k='k] by simp
 fix a b :: 'k assume a: "a\<in>range(of_rat::rat\<Rightarrow>'k)" and b: "b\<in>range(of_rat::rat\<Rightarrow>'k)"
 obtain q where q: "a=of_rat q" by (rule rangeE[OF a])
 obtain r where r: "b=of_rat r" by (rule rangeE[OF b])
 show "rational_seed_map(a+b)=rational_seed_map a+rational_seed_map b"
  unfolding q r by (simp only: of_rat_add[symmetric] rational_seed_equation)
next
 fix a b :: 'k assume a: "a\<in>range(of_rat::rat\<Rightarrow>'k)" and b: "b\<in>range(of_rat::rat\<Rightarrow>'k)"
 obtain q where q: "a=of_rat q" by (rule rangeE[OF a])
 obtain r where r: "b=of_rat r" by (rule rangeE[OF b])
 show "rational_seed_map(a*b)=rational_seed_map a*rational_seed_map b"
  unfolding q r by (simp only: of_rat_mult[symmetric] rational_seed_equation)
next
 show "inj_on (rational_seed_map::'k\<Rightarrow>complex) (range of_rat)"
 proof (rule inj_onI)
  fix a b :: 'k assume a: "a\<in>range of_rat" and b: "b\<in>range of_rat" and eq: "rational_seed_map a=rational_seed_map b"
  obtain q where q: "a=of_rat q" by (rule rangeE[OF a])
 obtain r where r: "b=of_rat r" by (rule rangeE[OF b])
  have "q=r" using eq by (simp only: q r rational_seed_equation of_rat_eq_iff)
  then show "a=b" by (simp only: q r)
 qed
qed
lemma division_carrier_contains_rationals:
 fixes E :: "'k::field_char_0 set"
 assumes closed: "division_subring_on E"
 shows "range(of_rat::rat\<Rightarrow>'k)\<subseteq>E"
proof -
 have zero: "0\<in>E" and one: "1\<in>E" and neg: "\<And>x. x\<in>E \<Longrightarrow> -x\<in>E"
 and inv: "\<And>x. x\<in>E \<Longrightarrow> inverse x\<in>E"
 and add: "\<And>x y. x\<in>E \<Longrightarrow> y\<in>E \<Longrightarrow> x+y\<in>E"
 and mult: "\<And>x y. x\<in>E \<Longrightarrow> y\<in>E \<Longrightarrow> x*y\<in>E"
 using closed unfolding division_subring_on_def by blast+
 have nat: "of_nat n\<in>E" for n by (induction n) (simp_all add: zero one add)
 have integer: "of_int z\<in>E" for z
 proof -
  obtain m n where z: "z=int m-int n" by (rule int_diff_cases)
  show ?thesis unfolding z of_int_diff
    by (simp only: of_int_of_nat_eq diff_conv_add_uminus; rule add[OF nat neg[OF nat]])
 qed
 have rat: "of_rat q\<in>E" for q
 proof (cases q)
  case (Fract a b)
  have nz: "b\<noteq>0" using Fract(2) by arith
  show ?thesis unfolding Fract(1) of_rat_rat[OF nz] divide_inverse
    by (rule mult[OF integer inv[OF integer]])
 qed
 show ?thesis using rat by auto
qed

lemma rational_seed_natural:
 "rational_seed_map(of_nat n::'k::field_char_0)=(of_nat n::complex)"
 using rational_seed_equation[where q="of_nat n" and 'k='k] by simp
lemma rational_seed_fraction_control:
 "rational_seed_map(of_rat(3/2)::'k::field_char_0)=(3/2::complex)"
 using rational_seed_equation[where q="3/2" and 'k='k] by (simp add: of_rat_divide)

section \<open>Countable Carrier Enumeration\<close>

primrec generated_carrier_stages :: "'k::field set \<Rightarrow> (nat \<Rightarrow> 'k) \<Rightarrow> nat \<Rightarrow> 'k set" where
  "generated_carrier_stages S0 e 0 = S0"
| "generated_carrier_stages S0 e (Suc n) = division_closure (insert (e n) (generated_carrier_stages S0 e n))"

primrec chosen_carrier_stage_maps :: "(nat \<Rightarrow> 'k::field set) \<Rightarrow> (nat \<Rightarrow> 'k) \<Rightarrow>
    ('k \<Rightarrow> 'l::field) \<Rightarrow> nat \<Rightarrow> 'k \<Rightarrow> 'l" where
  "chosen_carrier_stage_maps S e f0 0 = f0"
| "chosen_carrier_stage_maps S e f0 (Suc n) =
    (SOME g. dixmier_carrier_field_embedding (division_closure (insert (e n) (S n))) g \<and>
      (\<forall>x\<in>S n. g x = chosen_carrier_stage_maps S e f0 n x))"

lemma generated_carrier_stages_increasing:
  "generated_carrier_stages S0 e n \<subseteq> generated_carrier_stages S0 e (Suc n)"
  using division_closure_contains[of "insert (e n) (generated_carrier_stages S0 e n)"] by simp
lemma generated_carrier_stages_inside:
  assumes closed: "division_subring_on E" and seed: "S0 \<subseteq> E" and enumeration: "\<And>n. e n \<in> E"
  shows "generated_carrier_stages S0 e n \<subseteq> E"
proof (induction n)
  case 0 show ?case by (simp only: generated_carrier_stages.simps seed)
next
  case (Suc n)
  show ?case unfolding generated_carrier_stages.simps
    by (rule division_closure_least[OF closed]) (use Suc.IH enumeration[of n] in auto)
qed
lemma generated_carrier_stages_union:
  assumes closed: "division_subring_on E" and seed: "S0 \<subseteq> E" and enumeration: "range e=E"
  shows "(\<Union>n. generated_carrier_stages S0 e n)=E"
proof (rule subset_antisym)
  have en: "e n \<in> E" for n using enumeration by blast
  have inside: "generated_carrier_stages S0 e n \<subseteq> E" for n
  proof (rule generated_carrier_stages_inside)
    show "division_subring_on E" by (rule closed)
    show "S0 \<subseteq> E" by (rule seed)
    show "\<And>m. e m \<in> E" by (rule en)
  qed
  show "(\<Union>n. generated_carrier_stages S0 e n) \<subseteq> E"
    using inside by blast
next
  show "E \<subseteq> (\<Union>n. generated_carrier_stages S0 e n)"
  proof
    fix x assume "x \<in> E"
    then obtain n where x: "x=e n" using enumeration by blast
    have "x \<in> generated_carrier_stages S0 e (Suc n)"
      unfolding generated_carrier_stages.simps x by (rule division_closure_generator) simp
    then show "x \<in> (\<Union>n. generated_carrier_stages S0 e n)" by blast
  qed
qed

text \<open>This generic theorem is deliberately conditional on one-generator
extension. The later complex theorem discharges that premise.\<close>
theorem conditional_countable_carrier_extension:
  fixes E S0 :: "'k::field set" and f0 :: "'k \<Rightarrow> 'l::field"
  assumes closed: "division_subring_on E" and count: "countable E"
    and seed: "S0 \<subseteq> E" and initial: "dixmier_carrier_field_embedding S0 f0"
    and extend: "\<And>S F a. S \<subseteq> E \<Longrightarrow> division_subring_on S \<Longrightarrow> countable S \<Longrightarrow>
      dixmier_carrier_field_embedding S F \<Longrightarrow> a \<in> E \<Longrightarrow>
      \<exists>G::'k \<Rightarrow> 'l. dixmier_carrier_field_embedding (division_closure (insert a S)) G \<and>
        (\<forall>x\<in>S. G x=F x)"
  shows "\<exists>g::'k \<Rightarrow> 'l. dixmier_carrier_field_embedding E g \<and>
    (\<forall>x\<in>S0. g x=f0 x) \<and> (\<forall>x. x \<notin> E \<longrightarrow> g x=0)"
proof -
  have zero: "0 \<in> E" using closed unfolding division_subring_on_def by blast
  have ne: "E \<noteq> {}" using zero by blast
  let ?e = "from_nat_into E"
  let ?S = "generated_carrier_stages S0 ?e"
  let ?F = "chosen_carrier_stage_maps ?S ?e f0"
  have en: "?e n \<in> E" for n by (rule from_nat_into[OF ne])
  have erange: "range ?e=E" by (rule range_from_nat_into[OF ne count])
  have inside: "?S n \<subseteq> E" for n
  proof (rule generated_carrier_stages_inside)
    show "division_subring_on E" by (rule closed)
    show "S0 \<subseteq> E" by (rule seed)
    show "\<And>m. ?e m \<in> E" by (rule en)
  qed
  have stage_count: "countable (?S n)" for n by (rule countable_subset[OF inside count])
  have union: "(\<Union>n. ?S n)=E" by (rule generated_carrier_stages_union[OF closed seed erange])
  have choice: "dixmier_carrier_field_embedding (?S (Suc n)) (?F (Suc n)) \<and>
      (\<forall>x\<in>?S n. ?F (Suc n) x=?F n x)"
    if current: "dixmier_carrier_field_embedding (?S n) (?F n)" for n
  proof -
    have stage_closed: "division_subring_on (?S n)"
      by (rule dixmier_carrier_field_embedding.carrier_closed[OF current])
    have ex: "\<exists>G::'k \<Rightarrow> 'l. dixmier_carrier_field_embedding (division_closure (insert (?e n) (?S n))) G \<and>
        (\<forall>x\<in>?S n. G x=?F n x)"
      by (rule extend[OF inside stage_closed stage_count current en])
    have chosen: "dixmier_carrier_field_embedding (division_closure (insert (?e n) (?S n)))
        (SOME G. dixmier_carrier_field_embedding (division_closure (insert (?e n) (?S n))) G \<and>
          (\<forall>x\<in>?S n. G x=?F n x)) \<and>
      (\<forall>x\<in>?S n. (SOME G. dixmier_carrier_field_embedding (division_closure (insert (?e n) (?S n))) G \<and>
          (\<forall>x\<in>?S n. G x=?F n x)) x=?F n x)"
      by (rule someI_ex[OF ex])
    show ?thesis
      unfolding chosen_carrier_stage_maps.simps generated_carrier_stages.simps
      by (rule chosen)
  qed
  have embeddings: "dixmier_carrier_field_embedding (?S n) (?F n)" for n
  proof (induction n)
    case 0 show ?case
      by (simp only: generated_carrier_stages.simps chosen_carrier_stage_maps.simps initial)
  next
    case (Suc n) show ?case by (rule conjunct1[OF choice[OF Suc.IH]])
  qed
  have agreement: "?F (Suc n) x=?F n x" if "x \<in> ?S n" for n x
    by (rule bspec[OF conjunct2[OF choice[OF embeddings]] that])
  interpret chain: compatible_carrier_chain ?S ?F
  proof (rule compatible_carrier_chain.intro)
    show "?S n \<subseteq> ?S (Suc n)" for n by (rule generated_carrier_stages_increasing)
    show "dixmier_carrier_field_embedding (?S n) (?F n)" for n by (rule embeddings)
    show "x \<in> ?S n \<Longrightarrow> ?F (Suc n) x=?F n x" for n x by (rule agreement)
  qed
  let ?g = "carrier_chain_map ?S ?F"
  have result: "dixmier_carrier_field_embedding E ?g"
    using chain.chain_union_embedding by (simp only: union)
  have agrees: "?g x=f0 x" if "x \<in> S0" for x
  proof -
    have x0: "x \<in> ?S 0" using that by (simp only: generated_carrier_stages.simps)
    show ?thesis using chain.chain_map_on_stage[OF x0]
      by (simp only: chosen_carrier_stage_maps.simps)
  qed
  have outside: "?g x=0" if "x \<notin> E" for x
    by (rule chain.chain_map_outside) (simp only: union that simp_thms)
  show ?thesis
  proof (rule exI[of _ ?g], intro conjI)
    show "dixmier_carrier_field_embedding E ?g" by (rule result)
    show "\<forall>x\<in>S0. ?g x=f0 x" by (intro ballI agrees)
    show "\<forall>x. x \<notin> E \<longrightarrow> ?g x=0" by (intro allI impI outside)
  qed
qed

section \<open>Carrier Subring Transport\<close>

lemma subring_unital_subring_on:
  assumes sr: "subring A (nc_type_ring :: 'k::field ring)"
  shows "unital_subring_on A"
proof -
  have zero: "0 \<in> A" using subringE(2)[OF sr] by simp
  have one: "1 \<in> A" using subringE(3)[OF sr] by simp
  have neg: "-a \<in> A" if "a \<in> A" for a
    using subringE(5)[OF sr that] by (simp only: nc_type_ring_a_inv)
  have mul: "a*b \<in> A" if "a \<in> A" "b \<in> A" for a b
    using subringE(6)[OF sr that] by simp
  have add: "a+b \<in> A" if "a \<in> A" "b \<in> A" for a b
    using subringE(7)[OF sr that] by simp
  show ?thesis unfolding unital_subring_on_def
  proof (intro conjI)
    show "0 \<in> A" by (rule zero)
    show "1 \<in> A" by (rule one)
    show "\<forall>a\<in>A. -a \<in> A" by (intro ballI neg)
    show "\<forall>a\<in>A. \<forall>b\<in>A. a+b \<in> A \<and> a*b \<in> A" by (intro ballI conjI add mul)
  qed
qed

lemma carrier_ring_embedding_of_record_hom:
  fixes A :: "'k::field set" and h :: "'k \<Rightarrow> 'l::field"
  assumes sr: "subring A (nc_type_ring :: 'k ring)"
    and hom: "h \<in> ring_hom (carrier_type_ring A) (nc_type_ring :: 'l ring)"
    and inj: "inj_on h A"
  shows "dixmier_carrier_ring_embedding A h"
proof -
  have closed: "unital_subring_on A" by (rule subring_unital_subring_on[OF sr])
  have one: "h 1=1" using ring_hom_one[OF hom] by simp
  have add: "h(a+b)=h a+h b" if "a \<in> A" "b \<in> A" for a b
    using ring_hom_add[OF hom, of a b] that by simp
  have mult: "h(a*b)=h a*h b" if "a \<in> A" "b \<in> A" for a b
    using ring_hom_mult[OF hom, of a b] that by simp
  show ?thesis by unfold_locales (fact closed one add mult inj)+
qed

lemma ring_hom_image_restriction:
  assumes hom: "e \<in> ring_hom R S"
  shows "e \<in> ring_hom R (S \<lparr>carrier := e ` carrier R\<rparr>)"
  by (rule ring_hom_memI)
     (auto intro: imageI simp: ring_hom_mult[OF hom] ring_hom_add[OF hom] ring_hom_one[OF hom])
lemma injective_ring_hom_image_iso:
  assumes hom: "e \<in> ring_hom R S" and inj: "inj_on e (carrier R)"
  shows "e \<in> ring_iso R (S \<lparr>carrier := e ` carrier R\<rparr>)"
  using ring_hom_image_restriction[OF hom] inj
  by (simp add: ring_iso_def bij_betw_def)

lemma injective_iso_transport_ring_embedding:
  fixes A :: "'k::field set" and Q :: "'q ring" and e :: "'q \<Rightarrow> 'k" and H :: "'q \<Rightarrow> 'l::field"
  assumes qr: "ring Q" and sr: "subring A (nc_type_ring :: 'k ring)"
    and iso: "e \<in> ring_iso Q (carrier_type_ring A)"
    and hom: "H \<in> ring_hom Q (nc_type_ring :: 'l ring)"
    and injH: "inj_on H (carrier Q)"
  shows "dixmier_carrier_ring_embedding A (H \<circ> inv_into (carrier Q) e)"
proof -
  let ?v = "inv_into (carrier Q) e"
  have vi: "?v \<in> ring_iso (carrier_type_ring A) Q" by (rule ring_iso_set_sym[OF qr iso])
  have vh: "?v \<in> ring_hom (carrier_type_ring A) Q" using vi unfolding ring_iso_def by blast
  have vinj: "inj_on ?v (carrier (carrier_type_ring A))"
    by (rule bij_betw_imp_inj_on[OF ring_iso_memE(5)[OF vi]])
  have gh: "H \<circ> ?v \<in> ring_hom (carrier_type_ring A) (nc_type_ring :: 'l ring)"
    by (rule ring_hom_trans[OF vh hom])
  have gi: "inj_on (H \<circ> ?v) A"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> A" and y: "y \<in> A" and eq: "(H \<circ> ?v) x=(H \<circ> ?v) y"
    have xc: "x \<in> carrier (carrier_type_ring A)" using x by simp
    have yc: "y \<in> carrier (carrier_type_ring A)" using y by simp
    have vx: "?v x \<in> carrier Q" by (rule ring_hom_closed[OF vh xc])
    have vy: "?v y \<in> carrier Q" by (rule ring_hom_closed[OF vh yc])
    have heq: "H (?v x)=H (?v y)" using eq by (simp only: comp_apply)
    have veq: "?v x=?v y" by (rule inj_onD[OF injH heq vx vy])
    show "x=y" by (rule inj_onD[OF vinj veq xc yc])
  qed
  show ?thesis by (rule carrier_ring_embedding_of_record_hom[OF sr gh gi])
qed

lemma simple_extension_division_closure:
  fixes E :: "'k::field set" and a :: 'k
  assumes closed: "division_subring_on E"
  shows "division_closure (ring.simple_extension (nc_type_ring :: 'k ring) E a) = division_closure (insert a E)"
proof -
  interpret K: field "nc_type_ring :: 'k ring" by (rule nc_type_ring_field)
  let ?A = "ring.simple_extension (nc_type_ring :: 'k ring) E a"
  let ?D = "division_closure (insert a E)"
  have sr: "subring E (nc_type_ring :: 'k ring)" by (rule carrier_type_ring_subring[OF closed])
  have ec: "E \<subseteq> carrier (nc_type_ring :: 'k ring)" by (simp add: nc_type_ring_def)
  have ac: "a \<in> carrier (nc_type_ring :: 'k ring)" by (simp add: nc_type_ring_def)
  have ea: "E \<subseteq> ?A" by (rule K.simple_extension_incl[OF ec ac])
  have aa: "a \<in> ?A" by (rule K.simple_extension_mem[OF sr ac])
  have intoA: "insert a E \<subseteq> division_closure ?A"
    using ea aa division_closure_contains[of ?A] by blast
  have lower: "?D \<subseteq> division_closure ?A"
    by (rule division_closure_least[OF division_closure_is_division_subring intoA])
  have dsr: "subring ?D (nc_type_ring :: 'k ring)"
    by (rule carrier_type_ring_subring[OF division_closure_is_division_subring])
  have ed: "E \<subseteq> ?D" using division_closure_contains[of "insert a E"] by blast
  have ad: "a \<in> ?D" by (rule division_closure_generator) simp
  have ain: "?A \<subseteq> ?D" by (rule K.simple_extension_subring_incl[OF dsr ed ad])
  have upper: "division_closure ?A \<subseteq> ?D"
    by (rule division_closure_least[OF division_closure_is_division_subring ain])
  show ?thesis by (rule subset_antisym[OF upper lower])
qed

section \<open>Transcendental Carrier Extension\<close>

text \<open>The polynomial-value carrier is only a subring in this branch.
Injective transport is proved directly; the reviewed fraction extension then
passes to its division closure.\<close>
theorem transcendental_carrier_extension_with_representatives:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex" and a :: 'k
  assumes emb: "dixmier_carrier_field_embedding E f"
    and count: "countable E"
    and trans: "ring.transcendental (nc_type_ring :: 'k ring) E a"
  shows "\<exists>z::complex. \<exists>g::'k \<Rightarrow> complex.
    dixmier_carrier_field_embedding (division_closure (insert a E)) g \<and>
    (\<forall>c\<in>E. g c=f c) \<and> g a=z \<and>
    (\<forall>q\<in>carrier (carrier_polynomial_ring E).
      g (ring.eval (nc_type_ring :: 'k ring) q a) = mapped_polynomial_eval f z q)"
proof -
  interpret emb: dixmier_carrier_field_embedding E f by (rule emb)
  interpret K: field "nc_type_ring :: 'k ring" by (rule nc_type_ring_field)
  let ?U = "carrier_polynomial_ring E"
  let ?A = "ring.simple_extension (nc_type_ring :: 'k ring) E a"
  let ?ev = "\<lambda>q. ring.eval (nc_type_ring :: 'k ring) q a"
  have sr: "subring E (nc_type_ring :: 'k ring)" by (rule emb.source_carrier_subring)
  have ec: "E \<subseteq> carrier (nc_type_ring :: 'k ring)" by (rule subringE(1)[OF sr])
  have ac: "a \<in> carrier (nc_type_ring :: 'k ring)" by (simp add: nc_type_ring_def)
  have asr: "subring ?A (nc_type_ring :: 'k ring)" by (rule K.simple_extension_is_subring[OF sr ac])
  have ea: "E \<subseteq> ?A" by (rule K.simple_extension_incl[OF ec ac])
  have aa: "a \<in> ?A" by (rule K.simple_extension_mem[OF sr ac])
  have img: "?A = ?ev ` carrier ?U" by (rule K.simple_extension_as_eval_img[OF ec ac])
  interpret ev: ring_hom_ring ?U "nc_type_ring :: 'k ring" ?ev by (rule K.eval_ring_hom[OF sr ac])
  have einj: "inj_on ?ev (carrier ?U)" using trans by (simp only: K.transcendental_def)
  have iso: "?ev \<in> ring_iso ?U (carrier_type_ring ?A)"
    using injective_ring_hom_image_iso[OF ev.homh einj]
    by (simp only: img[symmetric] carrier_type_ring_def)
  obtain z where zinj: "inj_on (mapped_polynomial_eval f z) (carrier ?U)"
    using exists_injective_mapped_polynomial_evaluation[OF emb count] by blast
  let ?h = "mapped_polynomial_eval f z \<circ> inv_into (carrier ?U) ?ev"
  have hr: "dixmier_carrier_ring_embedding ?A ?h"
    by (rule injective_iso_transport_ring_embedding[OF emb.source_polynomial_ring asr iso
        emb.mapped_polynomial_eval_hom zinj])
  interpret h: dixmier_carrier_ring_embedding ?A ?h by (rule hr)
  have hrep: "?h (?ev q)=mapped_polynomial_eval f z q" if "q \<in> carrier ?U" for q
    by (rule quotient_iso_transport_representative[OF iso that])
  obtain g :: "'k \<Rightarrow> complex" where ge: "dixmier_carrier_field_embedding (division_closure ?A) g"
    and agreesA: "\<forall>x\<in>?A. g x=?h x"
    using h.exists_fraction_extension by blast
  have closure: "division_closure ?A = division_closure (insert a E)"
    by (rule simple_extension_division_closure[OF emb.carrier_closed])
  have gc: "dixmier_carrier_field_embedding (division_closure (insert a E)) g"
    using ge by (simp only: closure)
  have rep: "g (?ev q)=mapped_polynomial_eval f z q" if qm: "q \<in> carrier ?U" for q
  proof -
    have qa: "?ev q \<in> ?A" unfolding img by (rule imageI[OF qm])
    have "g (?ev q)=?h (?ev q)" by (rule agreesA[rule_format, OF qa])
    also have "...=mapped_polynomial_eval f z q" by (rule hrep[OF qm])
    finally show ?thesis .
  qed
  have agrees: "g c=f c" if ce: "c \<in> E" for c
  proof -
    have cm: "ring.poly_of_const (nc_type_ring :: 'k ring) c \<in> carrier ?U"
      by (rule emb.source_polynomial_const_member[OF ce])
    have "g c=g (?ev (ring.poly_of_const (nc_type_ring :: 'k ring) c))"
      by (simp only: nc_list_eval_const)
    also have "...=mapped_polynomial_eval f z (ring.poly_of_const (nc_type_ring :: 'k ring) c)"
      by (rule rep[OF cm])
    also have "...=f c" by (rule emb.mapped_polynomial_eval_const[OF ce])
    finally show ?thesis .
  qed
  have generator: "g a=z"
  proof -
    have "g a=g (?ev [1,0])" by (simp only: nc_list_eval_variable)
    also have "...=mapped_polynomial_eval f z [1,0]"
      by (rule rep[OF emb.source_polynomial_variable_member])
    also have "...=z" by (rule emb.mapped_polynomial_eval_variable)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule exI[of _ z], rule exI[of _ g], intro conjI)
    show "dixmier_carrier_field_embedding (division_closure (insert a E)) g" by (rule gc)
    show "\<forall>c\<in>E. g c=f c" by (intro ballI agrees)
    show "g a=z" by (rule generator)
    show "\<forall>q\<in>carrier ?U. g (?ev q)=mapped_polynomial_eval f z q" by (intro ballI rep)
  qed
qed

corollary transcendental_carrier_embedding_extension:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex" and a :: 'k
  assumes "dixmier_carrier_field_embedding E f" "countable E"
    "ring.transcendental (nc_type_ring :: 'k ring) E a"
  shows "\<exists>g::'k \<Rightarrow> complex. dixmier_carrier_field_embedding (division_closure (insert a E)) g \<and>
    (\<forall>c\<in>E. g c=f c)"
  using transcendental_carrier_extension_with_representatives[OF assms] by blast

theorem countable_carrier_one_generator_extension:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex" and a :: 'k
  assumes emb: "dixmier_carrier_field_embedding E f" and count: "countable E"
  shows "\<exists>g::'k \<Rightarrow> complex. dixmier_carrier_field_embedding (division_closure (insert a E)) g \<and>
    (\<forall>c\<in>E. g c=f c)"
proof (cases "ring.transcendental (nc_type_ring :: 'k ring) E a")
  case True show ?thesis by (rule transcendental_carrier_embedding_extension[OF emb count True])
next
  case False show ?thesis by (rule algebraic_carrier_embedding_extension[OF emb False])
qed

section \<open>Countable Complex Embedding\<close>

text \<open>The one-generator premise of the generic enumeration theorem is
fully discharged here. The ambient source type need not be countable.\<close>
theorem exists_countable_carrier_embedding_to_complex:
  fixes E :: "'k::field_char_0 set"
  assumes closed: "division_subring_on E" and count: "countable E"
  shows "\<exists>f::'k \<Rightarrow> complex. dixmier_carrier_field_embedding E f \<and>
    (\<forall>q::rat. f (of_rat q) = of_rat q) \<and> (\<forall>x. x \<notin> E \<longrightarrow> f x=0)"
proof -
  let ?S0 = "range (of_rat::rat \<Rightarrow> 'k)"
  have seed: "?S0 \<subseteq> E" by (rule division_carrier_contains_rationals[OF closed])
  have conditional: "\<exists>g::'k \<Rightarrow> complex. dixmier_carrier_field_embedding E g \<and>
    (\<forall>x\<in>?S0. g x=rational_seed_map x) \<and> (\<forall>x. x \<notin> E \<longrightarrow> g x=0)"
  proof (rule conditional_countable_carrier_extension[OF closed count seed rational_seed_embedding])
    fix S :: "'k set" and F :: "'k \<Rightarrow> complex" and a :: 'k
    assume "S \<subseteq> E" "division_subring_on S" and countS: "countable S"
      and embS: "dixmier_carrier_field_embedding S F" and "a \<in> E"
    show "\<exists>G::'k \<Rightarrow> complex. dixmier_carrier_field_embedding (division_closure (insert a S)) G \<and>
      (\<forall>x\<in>S. G x=F x)"
      by (rule countable_carrier_one_generator_extension[OF embS countS])
  qed
  obtain f :: "'k \<Rightarrow> complex" where emb: "dixmier_carrier_field_embedding E f"
    and agrees: "\<forall>x\<in>?S0. f x=rational_seed_map x"
    and outside: "\<forall>x. x \<notin> E \<longrightarrow> f x=0"
    using conditional by blast
  have rat: "f (of_rat q)=of_rat q" for q :: rat
  proof -
    have qr: "(of_rat q::'k) \<in> ?S0" by (rule rangeI)
    have "f (of_rat q)=rational_seed_map (of_rat q::'k)" by (rule agrees[rule_format, OF qr])
    also have "...=(of_rat q::complex)" by (rule rational_seed_equation)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule exI[of _ f], intro conjI)
    show "dixmier_carrier_field_embedding E f" by (rule emb)
    show "\<forall>q::rat. f (of_rat q)=of_rat q" by (intro allI rat)
    show "\<forall>x. x \<notin> E \<longrightarrow> f x=0" by (rule outside)
  qed
qed

corollary countable_carrier_embedding_exists:
  fixes E :: "'k::field_char_0 set"
  assumes "division_subring_on E" "countable E"
  shows "\<exists>f::'k \<Rightarrow> complex. dixmier_carrier_field_embedding E f"
  using exists_countable_carrier_embedding_to_complex[OF assms] by blast

text \<open>The whole-type specialization is the retained countable-field F3
contract: a unital field embedding commuting with the canonical rational maps.\<close>
theorem exists_rational_field_embedding_to_complex_of_countable:
  assumes count: "countable (UNIV::'k::field_char_0 set)"
  shows "\<exists>f::'k \<Rightarrow> complex. dixmier_field_embedding f \<and>
    (\<forall>q::rat. f (of_rat q)=of_rat q)"
proof -
  have closed: "division_subring_on (UNIV::'k set)" by (simp add: division_subring_on_def)
  obtain f :: "'k \<Rightarrow> complex" where emb: "dixmier_carrier_field_embedding UNIV f"
    and rat: "\<forall>q::rat. f (of_rat q)=of_rat q"
    using exists_countable_carrier_embedding_to_complex[OF closed count] by blast
  interpret e: dixmier_carrier_field_embedding UNIV f by (rule emb)
  have typed: "dixmier_field_embedding f"
  proof
    show "f 1=1" by (rule e.map_one)
    show "f(a+b)=f a+f b" for a b by (rule e.map_add_on) simp_all
    show "f(a*b)=f a*f b" for a b by (rule e.map_mult_on) simp_all
    show "inj f" by (rule e.injective_on)
  qed
  show ?thesis by (rule exI[of _ f]) (simp only: typed rat simp_thms)
qed

corollary exists_countable_rational_algebra_embedding:
  assumes count: "countable (UNIV::'k::field_char_0 set)"
  shows "\<exists>f::'k \<Rightarrow> complex. dixmier_field_embedding f \<and>
    (\<forall>q::rat. f (of_rat q)=of_rat q) \<and>
    (\<forall>q::rat. \<forall>x::'k. f (of_rat q*x)=of_rat q*f x)"
proof -
  obtain f :: "'k \<Rightarrow> complex" where emb: "dixmier_field_embedding f"
    and rat: "\<forall>q::rat. f (of_rat q)=of_rat q"
    using exists_rational_field_embedding_to_complex_of_countable[OF count] by blast
  interpret e: dixmier_field_embedding f by (rule emb)
  have scalar: "f (of_rat q*x)=of_rat q*f x" for q :: rat and x :: 'k
    by (simp only: e.map_mult rat[rule_format])
  show ?thesis
  proof (rule exI[of _ f], intro conjI)
    show "dixmier_field_embedding f" by (rule emb)
    show "\<forall>q::rat. f (of_rat q)=of_rat q" by (rule rat)
    show "\<forall>q::rat. \<forall>x::'k. f (of_rat q*x)=of_rat q*f x" by (intro allI scalar)
  qed
qed

section \<open>Carrier Mass Reduction\<close>

theorem mass_six_generation_from_complex:
  fixes P Q :: "'k::field_char_0 poly_operator"
  assumes complex_generation: "\<And>A B :: complex poly_operator.
      A \<in> weyl_algebra \<Longrightarrow> B \<in> weyl_algebra \<Longrightarrow>
      op_comp B A - op_comp A B = id \<Longrightarrow> weyl_mass A \<le> 6 \<Longrightarrow>
      op_adjoin {A,B} = weyl_algebra"
    and P: "P \<in> weyl_algebra" and Q: "Q \<in> weyl_algebra"
    and comm: "op_comp Q P - op_comp P Q = id"
    and mass: "weyl_mass P \<le> 6"
  shows "op_adjoin {P,Q} = weyl_algebra"
proof (rule conditional_carrier_mass_six_generation[OF _ complex_generation P Q comm mass])
  fix E :: "'k set"
  assume closed: "division_subring_on E" and count: "countable E"
  show "\<exists>f :: 'k \<Rightarrow> complex. dixmier_carrier_field_embedding E f"
    by (rule countable_carrier_embedding_exists[OF closed count])
qed

end
