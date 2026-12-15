theory Free_Word_Quotient
  imports "HOL-Library.Poly_Mapping" "HOL-Algebra.RingHom" "HOL-Algebra.QuotRing"
    Weyl_PBW_Core
begin

text \<open>Free noncommutative word algebra over two generators, sub-ideal quotient lifting,
Weyl relation ideal, and central scalar rings.\<close>

section \<open>Free Word Algebra\<close>

text \<open>A fresh noncommutative additive monoid of words. False denotes X
and True denotes Y. Addition of words is concatenation, not a commutative
exponent-vector operation.\<close>

datatype weyl_word = Word "bool list"

instantiation weyl_word :: monoid_add
begin

definition zero_weyl_word :: weyl_word where "0 = Word []"
definition plus_weyl_word :: "weyl_word \<Rightarrow> weyl_word \<Rightarrow> weyl_word" where
  "u + v = (case u of Word us \<Rightarrow> case v of Word vs \<Rightarrow> Word (us @ vs))"

instance
proof
  fix a b c :: weyl_word
  show "a + b + c = a + (b + c)"
    by (cases a; cases b; cases c) (simp add: plus_weyl_word_def)
  show "0 + a = a"
    by (cases a) (simp add: zero_weyl_word_def plus_weyl_word_def)
  show "a + 0 = a"
    by (cases a) (simp add: zero_weyl_word_def plus_weyl_word_def)
qed

end

lemma free_word_add [simp]: "Word u + Word v = Word (u @ v)"
  by (simp add: plus_weyl_word_def)
lemma free_word_zero: "(0 :: weyl_word) = Word []"
  by (rule zero_weyl_word_def)

type_synonym 'k weyl_free = "(weyl_word, 'k) poly_mapping"

definition free_scalar :: "'k::field \<Rightarrow> 'k weyl_free" where
  "free_scalar c = Poly_Mapping.single 0 c"
definition free_X :: "'k::field weyl_free" where
  "free_X = Poly_Mapping.single (Word [False]) 1"
definition free_Y :: "'k::field weyl_free" where
  "free_Y = Poly_Mapping.single (Word [True]) 1"
definition weyl_relation :: "'k::field weyl_free" where
  "weyl_relation = free_Y * free_X - free_X * free_Y - 1"

lemma free_mult_single:
  "Poly_Mapping.single (Word u) (a :: 'k::field) * Poly_Mapping.single (Word v) b =
   Poly_Mapping.single (Word (u @ v)) (a * b)"
  by (simp add: Poly_Mapping.mult_single)

lemma free_single_expansion:
  "f = (\<Sum>w\<in>Poly_Mapping.keys f. Poly_Mapping.single w (Poly_Mapping.lookup f w))"
  for f :: "'k::field weyl_free"
  by (rule poly_mapping_eqI)
     (simp add: Poly_Mapping.lookup_sum Poly_Mapping.lookup_single when_def
       sum.delta Poly_Mapping.in_keys_iff)

lemma free_induct [case_names zero add single]:
  assumes zero: "P 0"
    and add: "\<And>f g. P f \<Longrightarrow> P g \<Longrightarrow> P (f + g)"
    and single: "\<And>w c. P (Poly_Mapping.single w c)"
  shows "P (f :: 'k::field weyl_free)"
proof -
  have "P (\<Sum>w\<in>S. Poly_Mapping.single w (Poly_Mapping.lookup f w))" if "finite S" for S
    using that by (induction S rule: finite_induct) (auto intro: zero add single)
  then show ?thesis
    by (subst free_single_expansion) simp
qed

lemma free_scalar_zero [simp]: "free_scalar 0 = 0"
  by (simp add: free_scalar_def)
lemma free_scalar_one [simp]: "free_scalar 1 = 1"
  by (simp add: free_scalar_def Poly_Mapping.single_one)
lemma free_scalar_add:
  "free_scalar (a+b) = free_scalar a + free_scalar b"
  by (simp add: free_scalar_def Poly_Mapping.single_add)
lemma free_scalar_mult:
  "free_scalar (a*b) = free_scalar a * free_scalar b"
  by (simp add: free_scalar_def Poly_Mapping.mult_single)
lemma free_scalar_central:
  "free_scalar c * f = f * free_scalar c"
  for f :: "'k::field weyl_free"
  by (induction f rule: free_induct)
     (simp_all add: free_scalar_def Poly_Mapping.mult_single algebra_simps)

lemma free_XY_ne_YX:
  "free_X * free_Y \<noteq> (free_Y * free_X :: 'k::field weyl_free)"
proof
  assume eq: "free_X * free_Y = (free_Y * free_X :: 'k weyl_free)"
  have "Poly_Mapping.lookup (free_X * free_Y :: 'k weyl_free) (Word [False,True]) =
        Poly_Mapping.lookup (free_Y * free_X :: 'k weyl_free) (Word [False,True])"
    using eq by simp
  then show False
    by (simp add: free_X_def free_Y_def free_mult_single Poly_Mapping.lookup_single when_def)
qed

text \<open>The record bridge is deliberately noncommutative. The official
\<^verbatim>\<open>ring_from_type_algebra\<close> theorem has a \<^verbatim>\<open>comm_ring_1\<close> restriction.\<close>

definition nc_type_ring :: "'a::ring_1 ring" where
  "nc_type_ring = \<lparr>carrier = UNIV, monoid.mult = (*), monoid.one = 1, ring.zero = 0, ring.add = (+)\<rparr>"

lemma nc_type_ring_is_ring: "ring (nc_type_ring :: 'a::ring_1 ring)"
proof (rule ringI)
  show "abelian_group (nc_type_ring :: 'a ring)"
    by (rule abelian_groupI) (auto simp: nc_type_ring_def add.assoc add.commute add_eq_0_iff)
  show "Group.monoid (nc_type_ring :: 'a ring)"
    by (rule monoidI) (auto simp: nc_type_ring_def mult.assoc)
  show "\<And>x y z. x \<in> carrier (nc_type_ring :: 'a ring) \<Longrightarrow>
    y \<in> carrier nc_type_ring \<Longrightarrow> z \<in> carrier nc_type_ring \<Longrightarrow>
    monoid.mult nc_type_ring (ring.add nc_type_ring x y) z =
    ring.add nc_type_ring (monoid.mult nc_type_ring x z) (monoid.mult nc_type_ring y z)"
    by (simp add: nc_type_ring_def algebra_simps)
  show "\<And>x y z. x \<in> carrier (nc_type_ring :: 'a ring) \<Longrightarrow>
    y \<in> carrier nc_type_ring \<Longrightarrow> z \<in> carrier nc_type_ring \<Longrightarrow>
    monoid.mult nc_type_ring z (ring.add nc_type_ring x y) =
    ring.add nc_type_ring (monoid.mult nc_type_ring z x) (monoid.mult nc_type_ring z y)"
    by (simp add: nc_type_ring_def algebra_simps)
qed

definition free_ring :: "'k::field weyl_free ring" where
  "free_ring = nc_type_ring"
lemma free_ring_is_ring: "ring (free_ring :: 'k::field weyl_free ring)"
  by (simp add: free_ring_def nc_type_ring_is_ring)
lemma free_ring_simps [simp]:
  "carrier (free_ring :: 'k::field weyl_free ring) = UNIV"
  "monoid.mult (free_ring :: 'k::field weyl_free ring) = (*)"
  "ring.add (free_ring :: 'k::field weyl_free ring) = (+)"
  "monoid.one (free_ring :: 'k::field weyl_free ring) = 1"
  "ring.zero (free_ring :: 'k::field weyl_free ring) = 0"
  by (simp_all add: free_ring_def nc_type_ring_def)

definition weyl_relation_ideal :: "'k::field weyl_free set" where
  "weyl_relation_ideal = genideal free_ring {weyl_relation}"
lemma weyl_relation_ideal_is_ideal:
  "ideal (weyl_relation_ideal :: 'k::field weyl_free set) free_ring"
  unfolding weyl_relation_ideal_def
  by (rule ring.genideal_ideal[OF free_ring_is_ring]) simp
lemma weyl_relation_mem_ideal:
  "weyl_relation \<in> (weyl_relation_ideal :: 'k::field weyl_free set)"
  unfolding weyl_relation_ideal_def
  by (rule ring.genideal_self'[OF free_ring_is_ring]) simp

section \<open>Ideal Quotient Lift\<close>

text \<open>The ideal below need only be contained in the kernel. It is never
replaced by the full kernel. Definite description is used only after proving
that the image of every valid coset is a singleton.\<close>

definition ideal_quotient_lift :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a set \<Rightarrow> 'b" where
  "ideal_quotient_lift h C = the_elem (h ` C)"

locale contained_ideal_quotient =
  H: ring_hom_ring R S h + J: ideal I R
  for R and S and h and I +
  assumes ideal_in_kernel: "I \<subseteq> a_kernel R S h"
begin

lemma ideal_image_zero:
  assumes "i \<in> I"
  shows "h i = ring.zero S"
proof -
  have "i \<in> a_kernel R S h" by (rule subsetD[OF ideal_in_kernel assms])
  then have "i \<in> carrier R \<and> h i = ring.zero S"
    by (simp only: a_kernel_def' mem_Collect_eq)
  then show ?thesis by (rule conjunct2)
qed

lemma coset_image_singleton:
  assumes a: "a \<in> carrier R"
  shows "h ` a_r_coset R I a = {h a}"
proof -
  have equal: "h (ring.add R i a) = h a" if "i \<in> I" for i
    using a J.Icarr[OF that] ideal_image_zero[OF that]
    by (simp add: H.hom_add)
  have self: "a \<in> a_r_coset R I a" by (rule J.a_rcos_self[OF a])
  show ?thesis using equal self
    by (auto simp: a_r_coset_def')
qed

lemma quotient_carrier_rep:
  "C \<in> carrier (FactRing R I) \<Longrightarrow>
    \<exists>a\<in>carrier R. C = a_r_coset R I a"
  by (auto simp: FactRing_def A_RCOSETS_def')

lemma quotient_mk_closed:
  "a \<in> carrier R \<Longrightarrow> a_r_coset R I a \<in> carrier (FactRing R I)"
  by (auto simp: FactRing_def A_RCOSETS_def')

lemma quotient_lift_mk:
  "a \<in> carrier R \<Longrightarrow> ideal_quotient_lift h (a_r_coset R I a) = h a"
  by (simp add: ideal_quotient_lift_def coset_image_singleton)

lemma quotient_lift_closed:
  assumes "C \<in> carrier (FactRing R I)"
  shows "ideal_quotient_lift h C \<in> carrier S"
proof -
  obtain a where a: "a \<in> carrier R" and C: "C = a_r_coset R I a"
    using quotient_carrier_rep[OF assms] by blast
  have "h a \<in> carrier S" by (rule H.hom_closed[OF a])
  then show ?thesis by (simp only: C quotient_lift_mk[OF a])
qed

lemma quotient_lift_ring_hom:
  "ideal_quotient_lift h \<in> ring_hom (FactRing R I) S"
proof (rule ring_hom_memI)
  show "\<And>C. C \<in> carrier (FactRing R I) \<Longrightarrow> ideal_quotient_lift h C \<in> carrier S"
    by (rule quotient_lift_closed)
  show "\<And>C D. C \<in> carrier (FactRing R I) \<Longrightarrow> D \<in> carrier (FactRing R I) \<Longrightarrow>
    ideal_quotient_lift h (monoid.mult (FactRing R I) C D) =
    monoid.mult S (ideal_quotient_lift h C) (ideal_quotient_lift h D)"
  proof -
    fix C D assume c: "C \<in> carrier (FactRing R I)" and d: "D \<in> carrier (FactRing R I)"
    obtain a where a: "a \<in> carrier R" and C: "C = a_r_coset R I a"
      using quotient_carrier_rep[OF c] by blast
    obtain b where b: "b \<in> carrier R" and D: "D = a_r_coset R I b"
      using quotient_carrier_rep[OF d] by blast
    show "ideal_quotient_lift h (monoid.mult (FactRing R I) C D) =
      monoid.mult S (ideal_quotient_lift h C) (ideal_quotient_lift h D)"
      by (simp add: C D FactRing_def J.rcoset_mult_add[OF a b]
        quotient_lift_mk a b H.hom_mult)
  qed
  show "\<And>C D. C \<in> carrier (FactRing R I) \<Longrightarrow> D \<in> carrier (FactRing R I) \<Longrightarrow>
    ideal_quotient_lift h (ring.add (FactRing R I) C D) =
    ring.add S (ideal_quotient_lift h C) (ideal_quotient_lift h D)"
  proof -
    fix C D assume c: "C \<in> carrier (FactRing R I)" and d: "D \<in> carrier (FactRing R I)"
    obtain a where a: "a \<in> carrier R" and C: "C = a_r_coset R I a"
      using quotient_carrier_rep[OF c] by blast
    obtain b where b: "b \<in> carrier R" and D: "D = a_r_coset R I b"
      using quotient_carrier_rep[OF d] by blast
    show "ideal_quotient_lift h (ring.add (FactRing R I) C D) =
      ring.add S (ideal_quotient_lift h C) (ideal_quotient_lift h D)"
      by (simp add: C D FactRing_def J.a_rcos_sum[OF a b]
        quotient_lift_mk a b H.hom_add)
  qed
  show "ideal_quotient_lift h (monoid.one (FactRing R I)) = monoid.one S"
    by (simp add: FactRing_def quotient_lift_mk)
qed

lemma quotient_lift_unique:
  assumes agrees: "\<And>a. a \<in> carrier R \<Longrightarrow> g (a_r_coset R I a) = h a"
    and C: "C \<in> carrier (FactRing R I)"
  shows "g C = ideal_quotient_lift h C"
proof -
  obtain a where a: "a \<in> carrier R" and Ca: "C = a_r_coset R I a"
    using quotient_carrier_rep[OF C] by blast
  show ?thesis by (simp only: Ca agrees[OF a] quotient_lift_mk[OF a])
qed

end

section \<open>Weyl Free Evaluation\<close>

lemma free_op_comp_zero_left [simp]: "op_comp 0 T = 0"
  by (rule ext) (simp add: op_comp_def)
lemma free_op_comp_zero_right [simp]: "poly_linear T \<Longrightarrow> op_comp T 0 = 0"
  by (rule ext) (simp add: op_comp_def poly_linear_zero_image)
lemma free_op_scalar_add:
  "op_scalar (a+b) = op_scalar a + op_scalar b"
  by (rule ext) (simp add: op_scalar_def smult_add_left)
lemma free_op_scalar_mult:
  "op_scalar (a*b) = op_comp (op_scalar a) (op_scalar b)"
  by (rule ext) (simp add: op_scalar_def op_comp_def smult_smult)
lemma free_op_scalar_zero [simp]: "op_scalar 0 = 0"
  by (rule ext) (simp add: op_scalar_def)
lemma free_op_scalar_one [simp]: "op_scalar 1 = id"
  by (rule ext) (simp add: op_scalar_def)
lemma free_op_smult_add:
  "(\<lambda>p. smult (a+b) (T p)) = (\<lambda>p. smult a (T p)) + (\<lambda>p. smult b (T p))"
  by (rule ext) (simp add: smult_add_left)

fun word_operator_list :: "bool list \<Rightarrow> 'k::field poly_operator" where
  "word_operator_list [] = id"
| "word_operator_list (b#bs) = op_comp (if b then y_op else x_op) (word_operator_list bs)"

definition word_operator :: "weyl_word \<Rightarrow> 'k::field poly_operator" where
  "word_operator w = (case w of Word bs \<Rightarrow> word_operator_list bs)"

lemma word_operator_list_linear [simp]: "poly_linear (word_operator_list bs)"
  by (induction bs) (auto simp: id_def[symmetric] intro: poly_linear_comp)
lemma word_operator_linear [simp]: "poly_linear (word_operator w)"
  by (cases w) (simp add: word_operator_def)
lemma word_operator_list_append:
  "word_operator_list (u@v) = op_comp (word_operator_list u) (word_operator_list v)"
  by (induction u) (simp_all add: op_comp_def)
lemma word_operator_add:
  "word_operator (u+v) = op_comp (word_operator u) (word_operator v)"
  by (cases u; cases v) (simp add: word_operator_def word_operator_list_append)
lemma word_operator_zero [simp]: "word_operator 0 = id"
  by (simp add: free_word_zero word_operator_def)
lemma word_operator_X [simp]: "word_operator (Word [False]) = x_op"
  by (simp add: word_operator_def)
lemma word_operator_Y [simp]: "word_operator (Word [True]) = y_op"
  by (simp add: word_operator_def)
lemma word_operator_list_in_weyl:
  "word_operator_list bs \<in> (weyl_algebra :: 'k::field poly_operator set)"
proof (induction bs)
  case Nil show ?case by (simp only: word_operator_list.simps weyl_algebra_def op_adjoin_id)
next
  case (Cons b bs)
  have gen: "(if b then y_op else x_op) \<in> (weyl_algebra :: 'k poly_operator set)" by simp
  show ?case unfolding word_operator_list.simps weyl_algebra_def
    by (rule op_adjoin.comp[OF gen[unfolded weyl_algebra_def]
      Cons.IH[unfolded weyl_algebra_def]])
qed
lemma word_operator_in_weyl: "word_operator w \<in> weyl_algebra"
  by (cases w) (simp add: word_operator_def word_operator_list_in_weyl)

definition evaluate_weyl_free :: "'k::field weyl_free \<Rightarrow> 'k poly_operator" where
  "evaluate_weyl_free f = (\<lambda>p. \<Sum>w\<in>Poly_Mapping.keys f.
    smult (Poly_Mapping.lookup f w) (word_operator w p))"

lemma evaluate_weyl_free_zero [simp]: "evaluate_weyl_free 0 = 0"
  by (rule ext) (simp add: evaluate_weyl_free_def)
lemma evaluate_weyl_free_single:
  "evaluate_weyl_free (Poly_Mapping.single w c) = (\<lambda>p. smult c (word_operator w p))"
  by (cases "c=0"; rule ext)
     (simp_all add: evaluate_weyl_free_def Poly_Mapping.keys_single Poly_Mapping.lookup_single)
lemma evaluate_weyl_free_add:
  "evaluate_weyl_free (f+g) = evaluate_weyl_free f + evaluate_weyl_free g"
proof (rule ext)
  fix p
  show "evaluate_weyl_free (f+g) p = (evaluate_weyl_free f + evaluate_weyl_free g) p"
    unfolding evaluate_weyl_free_def plus_fun_def
    by (rule Poly_Mapping.setsum_keys_plus_distrib) (simp_all add: smult_add_left)
qed
lemma evaluate_weyl_free_scalar [simp]: "evaluate_weyl_free (free_scalar c) = op_scalar c"
  by (simp add: free_scalar_def evaluate_weyl_free_single op_scalar_def)
lemma evaluate_weyl_free_one [simp]: "evaluate_weyl_free 1 = id"
  using evaluate_weyl_free_scalar[of 1] by simp
lemma evaluate_weyl_free_X [simp]: "evaluate_weyl_free free_X = x_op"
  by (simp add: free_X_def evaluate_weyl_free_single)
lemma evaluate_weyl_free_Y [simp]: "evaluate_weyl_free free_Y = y_op"
  by (simp add: free_Y_def evaluate_weyl_free_single)

lemma evaluate_weyl_free_linear [simp]: "poly_linear (evaluate_weyl_free f)"
proof (induction f rule: free_induct)
  case zero show ?case by (simp only: evaluate_weyl_free_zero poly_linear_zero)
next
  case (add f g)
  then show ?case unfolding evaluate_weyl_free_add by (blast intro: poly_linear_add)
next
  case (single w c)
  show ?case unfolding evaluate_weyl_free_single
    by (rule poly_linear_smult[OF word_operator_linear])
qed
lemma evaluate_weyl_free_in_weyl: "evaluate_weyl_free f \<in> weyl_algebra"
proof (induction f rule: free_induct)
  case zero show ?case by (simp only: evaluate_weyl_free_zero weyl_algebra_def op_adjoin_zero)
next
  case (add f g)
  then show ?case unfolding evaluate_weyl_free_add weyl_algebra_def by (rule op_adjoin.add)
next
  case (single w c)
  show ?case unfolding evaluate_weyl_free_single weyl_algebra_def
    by (rule op_adjoin_smult) (simp add: word_operator_in_weyl[unfolded weyl_algebra_def])
qed

lemma free_single_evaluation_product:
  "evaluate_weyl_free (Poly_Mapping.single u a * Poly_Mapping.single v b) =
    op_comp (evaluate_weyl_free (Poly_Mapping.single u a))
      (evaluate_weyl_free (Poly_Mapping.single v b))"
  by (rule ext)
     (simp add: Poly_Mapping.mult_single evaluate_weyl_free_single word_operator_add
       op_comp_def poly_linear_def[THEN iffD1, THEN conjunct2, rule_format] smult_smult)

lemma evaluate_weyl_free_mult:
  "evaluate_weyl_free (f*g) = op_comp (evaluate_weyl_free f) (evaluate_weyl_free g)"
proof (induction f rule: free_induct)
  case zero show ?case by (simp only: mult_zero_left evaluate_weyl_free_zero free_op_comp_zero_left)
next
  case (add f h)
  show ?case
    by (rule ext) (use add in \<open>simp add: distrib_right evaluate_weyl_free_add op_comp_def\<close>)
next
  case (single u a)
  show ?case
  proof (induction g rule: free_induct)
    case zero show ?case
      by (simp only: mult_zero_right evaluate_weyl_free_zero
        free_op_comp_zero_right[OF evaluate_weyl_free_linear])
  next
    case (add g h)
    have lin: "evaluate_weyl_free (Poly_Mapping.single u a) (p+q) =
      evaluate_weyl_free (Poly_Mapping.single u a) p +
      evaluate_weyl_free (Poly_Mapping.single u a) q" for p q
      using evaluate_weyl_free_linear[of "Poly_Mapping.single u a"]
      unfolding poly_linear_def by blast
    show ?case
      by (rule ext) (use add in \<open>simp add: distrib_left evaluate_weyl_free_add op_comp_def lin\<close>)
  next
    case (single v b)
    show ?case by (rule free_single_evaluation_product)
  qed
qed

lemma evaluate_weyl_free_minus:
  "evaluate_weyl_free (-f) = - evaluate_weyl_free f"
proof -
  have "evaluate_weyl_free f + evaluate_weyl_free (-f) = 0"
    using evaluate_weyl_free_add[of f "-f"] by simp
  then show ?thesis by (metis add_eq_0_iff)
qed
lemma evaluate_weyl_free_diff:
  "evaluate_weyl_free (f-g) = evaluate_weyl_free f - evaluate_weyl_free g"
  by (simp only: diff_conv_add_uminus evaluate_weyl_free_add evaluate_weyl_free_minus)

text \<open>Actual linear operators use composition in their ring record. No
pointwise function multiplication occurs in the algebra-homomorphism contract.\<close>

definition linear_operator_ring :: "'k::field poly_operator ring" where
  "linear_operator_ring = \<lparr>carrier = {T. poly_linear T}, monoid.mult = op_comp,
    monoid.one = id, ring.zero = 0, ring.add = (+)\<rparr>"

lemma linear_operator_ring_is_ring:
  "ring (linear_operator_ring :: 'k::field poly_operator ring)"
proof (rule ringI)
  show "abelian_group (linear_operator_ring :: 'k poly_operator ring)"
  proof (rule abelian_groupI)
    show "\<And>x y. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
      y \<in> carrier linear_operator_ring \<Longrightarrow>
      ring.add linear_operator_ring x y \<in> carrier linear_operator_ring"
      by (simp add: linear_operator_ring_def poly_linear_add)
    show "ring.zero (linear_operator_ring :: 'k poly_operator ring) \<in> carrier linear_operator_ring"
      by (simp add: linear_operator_ring_def)
    show "\<And>x y z. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
      y \<in> carrier linear_operator_ring \<Longrightarrow> z \<in> carrier linear_operator_ring \<Longrightarrow>
      ring.add linear_operator_ring (ring.add linear_operator_ring x y) z =
      ring.add linear_operator_ring x (ring.add linear_operator_ring y z)"
      by (simp add: linear_operator_ring_def add.assoc)
    show "\<And>x y. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
      y \<in> carrier linear_operator_ring \<Longrightarrow>
      ring.add linear_operator_ring x y = ring.add linear_operator_ring y x"
      by (simp add: linear_operator_ring_def add.commute)
    show "\<And>x. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
      ring.add linear_operator_ring (ring.zero linear_operator_ring) x = x"
      by (simp add: linear_operator_ring_def)
    show "\<And>x. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
      \<exists>y\<in>carrier linear_operator_ring. ring.add linear_operator_ring y x = ring.zero linear_operator_ring"
    proof -
      fix x :: "'k poly_operator"
      assume "x \<in> carrier linear_operator_ring"
      then have lin: "poly_linear x" by (simp add: linear_operator_ring_def)
      have "poly_linear (0-x)" by (rule poly_linear_diff[OF poly_linear_zero lin])
      then show "\<exists>y\<in>carrier linear_operator_ring. ring.add linear_operator_ring y x = ring.zero linear_operator_ring"
        by (intro bexI[of _ "-x"]) (simp_all add: linear_operator_ring_def)
    qed
  qed
  show "Group.monoid (linear_operator_ring :: 'k poly_operator ring)"
    by (rule monoidI) (auto simp: linear_operator_ring_def op_comp_assoc intro: poly_linear_comp)
  show "\<And>x y z. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
    y \<in> carrier linear_operator_ring \<Longrightarrow> z \<in> carrier linear_operator_ring \<Longrightarrow>
    monoid.mult linear_operator_ring (ring.add linear_operator_ring x y) z =
    ring.add linear_operator_ring (monoid.mult linear_operator_ring x z) (monoid.mult linear_operator_ring y z)"
    by (simp add: linear_operator_ring_def op_comp_add_left)
  show "\<And>x y z. x \<in> carrier (linear_operator_ring :: 'k poly_operator ring) \<Longrightarrow>
    y \<in> carrier linear_operator_ring \<Longrightarrow> z \<in> carrier linear_operator_ring \<Longrightarrow>
    monoid.mult linear_operator_ring z (ring.add linear_operator_ring x y) =
    ring.add linear_operator_ring (monoid.mult linear_operator_ring z x) (monoid.mult linear_operator_ring z y)"
    by (simp add: linear_operator_ring_def op_comp_add_right)
qed

lemma evaluate_weyl_free_ring_hom:
  "evaluate_weyl_free \<in> ring_hom (free_ring :: 'k::field weyl_free ring) linear_operator_ring"
  by (rule ring_hom_memI)
     (simp_all add: linear_operator_ring_def evaluate_weyl_free_mult evaluate_weyl_free_add)
lemma evaluate_weyl_free_ring_hom_ring:
  "ring_hom_ring (free_ring :: 'k::field weyl_free ring) linear_operator_ring evaluate_weyl_free"
  by (rule ring_hom_ringI2[OF free_ring_is_ring linear_operator_ring_is_ring evaluate_weyl_free_ring_hom])

lemma evaluate_weyl_free_relation:
  "evaluate_weyl_free (weyl_relation :: 'k::field weyl_free) = 0"
  by (simp add: weyl_relation_def evaluate_weyl_free_diff evaluate_weyl_free_mult yx_commutator)

lemma weyl_relation_ideal_subset_kernel:
  "(weyl_relation_ideal :: 'k::field weyl_free set) \<subseteq>
    a_kernel free_ring linear_operator_ring evaluate_weyl_free"
proof -
  have ki:
    "ideal (a_kernel (free_ring :: 'k weyl_free ring) linear_operator_ring evaluate_weyl_free) free_ring"
    by (rule ring_hom_ring.kernel_is_ideal[OF evaluate_weyl_free_ring_hom_ring])
  show ?thesis unfolding weyl_relation_ideal_def
    by (rule ring.genideal_minimal[OF free_ring_is_ring ki])
       (simp add: a_kernel_def' linear_operator_ring_def evaluate_weyl_free_relation)
qed

lemma evaluate_weyl_free_zero_on_relation_ideal:
  "f \<in> (weyl_relation_ideal :: 'k::field weyl_free set) \<Longrightarrow> evaluate_weyl_free f = 0"
  using weyl_relation_ideal_subset_kernel[where 'k='k]
  by (auto simp: a_kernel_def' linear_operator_ring_def)

section \<open>Relation Ideal Bridge\<close>

text \<open>This is the least LEFT ideal containing all two-sided multiples
of the relation. Right closure is proved separately, as in the Lean source.\<close>

definition weyl_relation_multiples :: "'k::field weyl_free set" where
  "weyl_relation_multiples = {u * weyl_relation * v |u v. True}"

inductive_set relation_left_span :: "'k::field weyl_free set" where
  multiple: "u * weyl_relation * v \<in> relation_left_span"
| zero: "0 \<in> relation_left_span"
| add: "p \<in> relation_left_span \<Longrightarrow> q \<in> relation_left_span \<Longrightarrow> p+q \<in> relation_left_span"
| left: "p \<in> relation_left_span \<Longrightarrow> u*p \<in> relation_left_span"

lemma relation_left_span_least:
  assumes "weyl_relation_multiples \<subseteq> L" "0 \<in> L"
    "\<And>p q. p \<in> L \<Longrightarrow> q \<in> L \<Longrightarrow> p+q \<in> L"
    "\<And>u p. p \<in> L \<Longrightarrow> u*p \<in> L"
  shows "(relation_left_span :: 'k::field weyl_free set) \<subseteq> L"
proof
  fix p assume "p \<in> (relation_left_span :: 'k weyl_free set)"
  then show "p \<in> L"
    by (induction rule: relation_left_span.induct)
       (use assms in \<open>auto simp: weyl_relation_multiples_def\<close>)
qed

lemma relation_left_span_neg:
  "p \<in> relation_left_span \<Longrightarrow> -p \<in> relation_left_span"
  using relation_left_span.left[of p "-1"] by simp

lemma relation_left_span_right:
  "p \<in> relation_left_span \<Longrightarrow> p*b \<in> relation_left_span"
proof (induction rule: relation_left_span.induct)
  case (multiple u v)
  have "u * weyl_relation * (v*b) \<in> relation_left_span" by (rule relation_left_span.multiple)
  then show ?case by (simp only: mult.assoc)
next
  case zero show ?case by (simp only: mult_zero_left relation_left_span.zero)
next
  case (add p q)
  then show ?case by (simp only: distrib_right) (rule relation_left_span.add)
next
  case (left p u)
  then show ?case by (simp only: mult.assoc) (rule relation_left_span.left)
qed

lemma free_additive_inverse:
  "a_inv (free_ring :: 'k::field weyl_free ring) p = -p"
proof -
  have pick: "(THE y. y = -p \<and> p = -y) = -p"
  proof (rule the_equality)
    show "-p = -p \<and> p = -(-p)"
    proof (rule conjI)
      show "-p = -p" by (rule refl)
      show "p = -(-p)" by (rule minus_minus[symmetric])
    qed
    fix y assume "y = -p \<and> p = -y"
    then show "y = -p" by (rule conjunct1)
  qed
  show ?thesis
    by (simp only: a_inv_def m_inv_def free_ring_def nc_type_ring_def
      ring_record_simps UNIV_I simp_thms add_eq_0_iff pick)
qed

lemma relation_left_span_is_ideal:
  "ideal (relation_left_span :: 'k::field weyl_free set) free_ring"
proof (rule idealI[OF free_ring_is_ring])
  show "subgroup (relation_left_span :: 'k weyl_free set) (add_monoid free_ring)"
  proof (rule subgroup.intro)
    show "(relation_left_span :: 'k weyl_free set) \<subseteq> carrier (add_monoid free_ring)" by simp
    show "\<And>x y. x \<in> (relation_left_span :: 'k weyl_free set) \<Longrightarrow>
      y \<in> relation_left_span \<Longrightarrow>
      monoid.mult (add_monoid free_ring) x y \<in> relation_left_span"
      by (simp only: monoid_record_simps free_ring_simps) (rule relation_left_span.add)
    show "monoid.one (add_monoid (free_ring :: 'k weyl_free ring)) \<in> relation_left_span"
      by (simp only: monoid_record_simps free_ring_simps relation_left_span.zero)
    show "\<And>x. x \<in> (relation_left_span :: 'k weyl_free set) \<Longrightarrow>
      m_inv (add_monoid free_ring) x \<in> relation_left_span"
      by (simp only: a_inv_def[symmetric] free_additive_inverse) (rule relation_left_span_neg)
  qed
  show "\<And>a x. a \<in> (relation_left_span :: 'k weyl_free set) \<Longrightarrow>
    x \<in> carrier free_ring \<Longrightarrow> monoid.mult free_ring x a \<in> relation_left_span"
    by (simp only: free_ring_simps) (rule relation_left_span.left)
  show "\<And>a x. a \<in> (relation_left_span :: 'k weyl_free set) \<Longrightarrow>
    x \<in> carrier free_ring \<Longrightarrow> monoid.mult free_ring a x \<in> relation_left_span"
    by (simp only: free_ring_simps) (rule relation_left_span_right)
qed

lemma relation_left_span_subset_generated:
  "(relation_left_span :: 'k::field weyl_free set) \<subseteq> weyl_relation_ideal"
proof -
  interpret J: ideal "(weyl_relation_ideal :: 'k weyl_free set)" free_ring
    by (rule weyl_relation_ideal_is_ideal)
  show ?thesis
  proof (rule relation_left_span_least)
    show "weyl_relation_multiples \<subseteq> (weyl_relation_ideal :: 'k weyl_free set)"
    proof -
      have multiple: "u * weyl_relation * v \<in> weyl_relation_ideal" for u v :: "'k weyl_free"
      proof -
        have left:
          "monoid.mult free_ring u weyl_relation \<in> (weyl_relation_ideal :: 'k weyl_free set)"
          by (rule J.I_l_closed[OF weyl_relation_mem_ideal]) simp
        have "monoid.mult free_ring (u * weyl_relation) v \<in> (weyl_relation_ideal :: 'k weyl_free set)"
          by (rule J.I_r_closed) (use left in simp_all)
        then show ?thesis by simp
      qed
      show ?thesis using multiple by (auto simp: weyl_relation_multiples_def)
    qed
    show "0 \<in> (weyl_relation_ideal :: 'k weyl_free set)"
      using additive_subgroup.zero_closed[OF ideal.axioms(1)[OF weyl_relation_ideal_is_ideal]]
      by (simp only: free_ring_simps)
    show "\<And>p q. p \<in> (weyl_relation_ideal :: 'k weyl_free set) \<Longrightarrow>
      q \<in> weyl_relation_ideal \<Longrightarrow> p+q \<in> weyl_relation_ideal"
      using additive_subgroup.a_closed[OF ideal.axioms(1)[OF weyl_relation_ideal_is_ideal]]
      by (simp only: free_ring_simps)
    show "\<And>u p. p \<in> (weyl_relation_ideal :: 'k weyl_free set) \<Longrightarrow> u*p \<in> weyl_relation_ideal"
      using J.I_l_closed by simp
  qed
qed

lemma generated_subset_relation_left_span:
  "(weyl_relation_ideal :: 'k::field weyl_free set) \<subseteq> relation_left_span"
proof -
  have rel: "(weyl_relation :: 'k weyl_free) \<in> relation_left_span"
    using relation_left_span.multiple[of 1 1] by simp
  show ?thesis unfolding weyl_relation_ideal_def
    by (rule ring.genideal_minimal[OF free_ring_is_ring relation_left_span_is_ideal])
       (use rel in auto)
qed

lemma relation_left_span_eq_generated:
  "(relation_left_span :: 'k::field weyl_free set) = weyl_relation_ideal"
  by (rule antisym[OF relation_left_span_subset_generated generated_subset_relation_left_span])

section \<open>Abstract Weyl Quotient\<close>

definition abstract_weyl_ring :: "'k::field weyl_free set ring" where
  "abstract_weyl_ring = FactRing free_ring weyl_relation_ideal"
definition abstract_mk :: "'k::field weyl_free \<Rightarrow> 'k weyl_free set" where
  "abstract_mk f = a_r_coset free_ring weyl_relation_ideal f"
definition abstract_X :: "'k::field weyl_free set" where
  "abstract_X = abstract_mk free_X"
definition abstract_Y :: "'k::field weyl_free set" where
  "abstract_Y = abstract_mk free_Y"
definition abstract_scalar :: "'k::field \<Rightarrow> 'k weyl_free set" where
  "abstract_scalar c = abstract_mk (free_scalar c)"
definition abstract_to_concrete :: "'k::field weyl_free set \<Rightarrow> 'k poly_operator" where
  "abstract_to_concrete = ideal_quotient_lift evaluate_weyl_free"

lemma weyl_contained_ideal_quotient:
  "contained_ideal_quotient (free_ring :: 'k::field weyl_free ring)
    linear_operator_ring evaluate_weyl_free weyl_relation_ideal"
  unfolding contained_ideal_quotient_def contained_ideal_quotient_axioms_def
  using evaluate_weyl_free_ring_hom_ring weyl_relation_ideal_is_ideal
    weyl_relation_ideal_subset_kernel by blast

lemma abstract_weyl_ring_is_ring:
  "ring (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  unfolding abstract_weyl_ring_def
  by (rule ideal.quotient_is_ring[OF weyl_relation_ideal_is_ideal])
lemma abstract_mk_ring_hom:
  "abstract_mk \<in> ring_hom (free_ring :: 'k::field weyl_free ring) abstract_weyl_ring"
  unfolding abstract_weyl_ring_def abstract_mk_def[abs_def]
  by (rule ideal.rcos_ring_hom[OF weyl_relation_ideal_is_ideal])
lemma abstract_mk_closed:
  "abstract_mk f \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  unfolding abstract_mk_def abstract_weyl_ring_def
  by (rule contained_ideal_quotient.quotient_mk_closed[OF weyl_contained_ideal_quotient]) simp
lemma abstract_representative:
  "C \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring) \<Longrightarrow>
    \<exists>f. C = abstract_mk f"
  unfolding abstract_mk_def abstract_weyl_ring_def
  using contained_ideal_quotient.quotient_carrier_rep[OF weyl_contained_ideal_quotient] by blast

lemma abstract_mk_add:
  "abstract_mk (f+g) = ring.add abstract_weyl_ring (abstract_mk f) (abstract_mk g)"
  using ring_hom_add[OF abstract_mk_ring_hom, of f g] by simp
lemma abstract_mk_mult:
  "abstract_mk (f*g) = monoid.mult abstract_weyl_ring (abstract_mk f) (abstract_mk g)"
  using ring_hom_mult[OF abstract_mk_ring_hom, of f g] by simp
lemma abstract_mk_one:
  "abstract_mk 1 = monoid.one (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  using ring_hom_one[OF abstract_mk_ring_hom] by simp
lemma abstract_mk_zero:
  "abstract_mk 0 = ring.zero (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  using ring_hom_zero[OF abstract_mk_ring_hom free_ring_is_ring abstract_weyl_ring_is_ring] by simp
lemma abstract_mk_equality:
  "f-g \<in> (weyl_relation_ideal :: 'k::field weyl_free set) \<longleftrightarrow>
    abstract_mk f = abstract_mk g"
  using ring.quotient_eq_iff_same_a_r_cos[OF free_ring_is_ring weyl_relation_ideal_is_ideal, of f g]
  by (simp add: abstract_mk_def a_minus_def free_additive_inverse)

lemma abstract_X_closed:
  "abstract_X \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (simp add: abstract_X_def abstract_mk_closed)
lemma abstract_Y_closed:
  "abstract_Y \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (simp add: abstract_Y_def abstract_mk_closed)
lemma abstract_scalar_closed:
  "abstract_scalar c \<in> carrier abstract_weyl_ring"
  by (simp add: abstract_scalar_def abstract_mk_closed)

lemma abstract_relation:
  "monoid.mult (abstract_weyl_ring :: 'k::field weyl_free set ring) abstract_Y abstract_X =
   ring.add abstract_weyl_ring (monoid.mult abstract_weyl_ring abstract_X abstract_Y)
     (monoid.one abstract_weyl_ring)"
proof -
  have diff: "(free_Y * free_X :: 'k weyl_free) - (free_X * free_Y + 1) = weyl_relation"
    by (simp add: weyl_relation_def diff_diff_add)
  have "abstract_mk (free_Y * free_X :: 'k weyl_free) = abstract_mk (free_X * free_Y + 1)"
    by (rule abstract_mk_equality[THEN iffD1]) (simp only: diff weyl_relation_mem_ideal)
  then show ?thesis
    by (simp only: abstract_mk_mult abstract_mk_add abstract_mk_one abstract_X_def[symmetric]
        abstract_Y_def[symmetric])
qed

lemma abstract_scalar_central:
  assumes "C \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  shows "monoid.mult abstract_weyl_ring (abstract_scalar c) C =
    monoid.mult abstract_weyl_ring C (abstract_scalar c)"
proof -
  obtain f where C: "C = abstract_mk f" using abstract_representative[OF assms] by blast
  show ?thesis
    by (simp only: C abstract_scalar_def abstract_mk_mult[symmetric] free_scalar_central)
qed

lemma abstract_to_concrete_mk:
  "abstract_to_concrete (abstract_mk f) = evaluate_weyl_free f"
  unfolding abstract_to_concrete_def abstract_mk_def
  by (rule contained_ideal_quotient.quotient_lift_mk[OF weyl_contained_ideal_quotient]) simp
lemma abstract_to_concrete_ring_hom:
  "abstract_to_concrete \<in> ring_hom (abstract_weyl_ring :: 'k::field weyl_free set ring)
    linear_operator_ring"
  unfolding abstract_to_concrete_def abstract_weyl_ring_def
  by (rule contained_ideal_quotient.quotient_lift_ring_hom[OF weyl_contained_ideal_quotient])
lemma abstract_to_concrete_X:
  "abstract_to_concrete abstract_X = x_op"
  by (simp add: abstract_X_def abstract_to_concrete_mk)
lemma abstract_to_concrete_Y:
  "abstract_to_concrete abstract_Y = y_op"
  by (simp add: abstract_Y_def abstract_to_concrete_mk)
lemma abstract_to_concrete_scalar:
  "abstract_to_concrete (abstract_scalar c) = op_scalar c"
  by (simp add: abstract_scalar_def abstract_to_concrete_mk)
lemma abstract_to_concrete_in_weyl:
  assumes "C \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  shows "abstract_to_concrete C \<in> weyl_algebra"
proof -
  obtain f where C: "C = abstract_mk f" using abstract_representative[OF assms] by blast
  show ?thesis by (simp only: C abstract_to_concrete_mk evaluate_weyl_free_in_weyl)
qed

lemma evaluate_weyl_free_surjective_on_weyl:
  assumes "T \<in> (weyl_algebra :: 'k::field poly_operator set)"
  shows "\<exists>f. evaluate_weyl_free f = T"
  using assms unfolding weyl_algebra_def
proof (induction rule: op_adjoin.induct)
  case (generator T)
  have "T = x_op \<or> T = y_op" using generator.hyps by simp
  then show ?case
  proof
    assume T: "T = x_op"
    show ?thesis by (rule exI[of _ free_X]) (simp only: evaluate_weyl_free_X T)
  next
    assume T: "T = y_op"
    show ?thesis by (rule exI[of _ free_Y]) (simp only: evaluate_weyl_free_Y T)
  qed
next
  case (scalar c)
  show ?case by (rule exI[of _ "free_scalar c"]) (rule evaluate_weyl_free_scalar)
next
  case (add T U)
  obtain f g where f: "evaluate_weyl_free f = T" and g: "evaluate_weyl_free g = U"
    using add.IH by blast
  show ?case by (rule exI[of _ "f+g"]) (simp only: evaluate_weyl_free_add f g)
next
  case (diff T U)
  obtain f g where f: "evaluate_weyl_free f = T" and g: "evaluate_weyl_free g = U"
    using diff.IH by blast
  show ?case by (rule exI[of _ "f-g"]) (simp only: evaluate_weyl_free_diff f g)
next
  case (comp T U)
  obtain f g where f: "evaluate_weyl_free f = T" and g: "evaluate_weyl_free g = U"
    using comp.IH by blast
  show ?case by (rule exI[of _ "f*g"]) (simp only: evaluate_weyl_free_mult f g)
qed

lemma abstract_to_concrete_surjective:
  assumes "T \<in> (weyl_algebra :: 'k::field poly_operator set)"
  shows "\<exists>C\<in>carrier abstract_weyl_ring. abstract_to_concrete C = T"
proof -
  obtain f where "evaluate_weyl_free f = T"
    using evaluate_weyl_free_surjective_on_weyl[OF assms] by blast
  then show ?thesis by (intro bexI[of _ "abstract_mk f"])
    (simp_all only: abstract_to_concrete_mk abstract_mk_closed)
qed

lemma abstract_to_concrete_image:
  "abstract_to_concrete ` carrier (abstract_weyl_ring :: 'k::field weyl_free set ring) = weyl_algebra"
  using abstract_to_concrete_surjective abstract_to_concrete_in_weyl by blast

section \<open>Central Scalar Ring\<close>

text \<open>The target ring can be noncommutative, have a proper carrier and
be trivial. The scalar map is not assumed injective.\<close>

definition central_lcomb :: "('a,'r) ring_scheme \<Rightarrow> ('k \<Rightarrow> 'a) \<Rightarrow>
    ('i \<Rightarrow> 'a) \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'k) \<Rightarrow> 'a" where
  "central_lcomb R s B S c = finsum R (\<lambda>u. monoid.mult R (s (c u)) (B u)) S"

locale central_scalar_ring =
  scalar: ring_hom_ring "(nc_type_ring :: 'k::field ring)" R s
  for R :: "('a,'r) ring_scheme" and s :: "'k::field \<Rightarrow> 'a" +
  assumes scalar_central: "\<And>c z. z \<in> carrier R \<Longrightarrow>
    monoid.mult R (s c) z = monoid.mult R z (s c)"
begin

lemma scalar_closed: "s c \<in> carrier R"
  by (rule scalar.hom_closed) (simp only: nc_type_ring_def ring_record_simps UNIV_I)
lemma scalar_zero: "s 0 = ring.zero R"
  using scalar.hom_zero by (simp only: nc_type_ring_def ring_record_simps)
lemma scalar_one: "s 1 = monoid.one R"
  using scalar.hom_one by (simp only: nc_type_ring_def ring_record_simps)
lemma scalar_add: "s (a+b) = ring.add R (s a) (s b)"
  using scalar.hom_add[of a b] by (simp only: nc_type_ring_def ring_record_simps UNIV_I)
lemma scalar_mult: "s (a*b) = monoid.mult R (s a) (s b)"
  using scalar.hom_mult[of a b] by (simp only: nc_type_ring_def ring_record_simps UNIV_I)

lemma lcomb_term_closed:
  "b \<in> carrier R \<Longrightarrow> monoid.mult R (s c) b \<in> carrier R"
  by (rule scalar.S.m_closed[OF scalar_closed])
lemma lcomb_terms_closed:
  "B \<in> S \<rightarrow> carrier R \<Longrightarrow>
    (\<lambda>u. monoid.mult R (s (c u)) (B u)) \<in> S \<rightarrow> carrier R"
  by (auto simp only: Pi_def intro: lcomb_term_closed)
lemma lcomb_closed:
  "B \<in> S \<rightarrow> carrier R \<Longrightarrow> central_lcomb R s B S c \<in> carrier R"
  unfolding central_lcomb_def by (rule scalar.S.finsum_closed) (rule lcomb_terms_closed)
lemma lcomb_empty: "central_lcomb R s B {} c = ring.zero R"
  by (simp only: central_lcomb_def scalar.S.finsum_empty)
lemma lcomb_insert:
  assumes "finite S" "u \<notin> S" "B \<in> insert u S \<rightarrow> carrier R"
  shows "central_lcomb R s B (insert u S) c =
    ring.add R (monoid.mult R (s (c u)) (B u)) (central_lcomb R s B S c)"
  unfolding central_lcomb_def
  by (rule scalar.S.finsum_insert[OF assms(1,2)])
     (use assms(3) in \<open>auto simp only: Pi_def intro: lcomb_term_closed\<close>)

lemma lcomb_cong:
  assumes "B \<in> S \<rightarrow> carrier R" "\<And>u. u \<in> S \<Longrightarrow> c u = d u"
  shows "central_lcomb R s B S c = central_lcomb R s B S d"
  unfolding central_lcomb_def
  by (rule scalar.S.finsum_cong'[OF refl lcomb_terms_closed[OF assms(1)]])
     (simp only: assms(2))

lemma lcomb_zero:
  assumes "B \<in> S \<rightarrow> carrier R"
  shows "central_lcomb R s B S (\<lambda>_. 0) = ring.zero R"
proof -
  have "central_lcomb R s B S (\<lambda>_. 0) = finsum R (\<lambda>_. ring.zero R) S"
    unfolding central_lcomb_def
  proof (rule scalar.S.finsum_cong'[OF refl])
    show "(\<lambda>_. ring.zero R) \<in> S \<rightarrow> carrier R" by (auto simp: Pi_def)
    show "\<And>u. u \<in> S \<Longrightarrow> monoid.mult R (s 0) (B u) = ring.zero R"
      using assms by (auto simp only: Pi_def scalar_zero intro: scalar.S.l_null)
  qed
  then show ?thesis by (simp only: scalar.S.finsum_zero)
qed

lemma lcomb_add:
  assumes B: "B \<in> S \<rightarrow> carrier R"
  shows "central_lcomb R s B S (\<lambda>u. c u + d u) =
    ring.add R (central_lcomb R s B S c) (central_lcomb R s B S d)"
proof -
  have term_eq: "monoid.mult R (s (c u + d u)) (B u) =
    ring.add R (monoid.mult R (s (c u)) (B u)) (monoid.mult R (s (d u)) (B u))"
    if "u \<in> S" for u
  proof -
    have Bu: "B u \<in> carrier R" using B that by (simp add: Pi_def)
    show ?thesis unfolding scalar_add
      by (rule scalar.S.l_distr[OF scalar_closed scalar_closed Bu])
  qed
  have closed: "(\<lambda>u. ring.add R (monoid.mult R (s (c u)) (B u))
      (monoid.mult R (s (d u)) (B u))) \<in> S \<rightarrow> carrier R"
    using B by (auto simp only: Pi_def intro: scalar.S.a_closed lcomb_term_closed)
  have "central_lcomb R s B S (\<lambda>u. c u+d u) =
    finsum R (\<lambda>u. ring.add R (monoid.mult R (s (c u)) (B u))
      (monoid.mult R (s (d u)) (B u))) S"
    unfolding central_lcomb_def by (rule scalar.S.finsum_cong'[OF refl closed]) (rule term_eq)
  also have "... = ring.add R (central_lcomb R s B S c) (central_lcomb R s B S d)"
    unfolding central_lcomb_def
      by (rule scalar.S.finsum_addf[OF lcomb_terms_closed[OF B] lcomb_terms_closed[OF B]])
  finally show ?thesis .
qed

lemma lcomb_scale:
  assumes fin: "finite S" and B: "B \<in> S \<rightarrow> carrier R"
  shows "central_lcomb R s B S (\<lambda>u. d * c u) =
    monoid.mult R (s d) (central_lcomb R s B S c)"
proof -
  have closed: "(\<lambda>u. monoid.mult R (s d) (monoid.mult R (s (c u)) (B u))) \<in> S \<rightarrow> carrier R"
    using B by (auto simp only: Pi_def intro: scalar.S.m_closed scalar_closed lcomb_term_closed)
  have "central_lcomb R s B S (\<lambda>u. d*c u) =
    finsum R (\<lambda>u. monoid.mult R (s d) (monoid.mult R (s (c u)) (B u))) S"
    unfolding central_lcomb_def
  proof (rule scalar.S.finsum_cong'[OF refl closed])
    fix u assume "u \<in> S"
    then have "B u \<in> carrier R" using B by (simp add: Pi_def)
    then show "monoid.mult R (s (d*c u)) (B u) =
      monoid.mult R (s d) (monoid.mult R (s (c u)) (B u))"
      by (simp only: scalar_mult; rule scalar.S.m_assoc[OF scalar_closed scalar_closed])
  qed
  also have "... = monoid.mult R (s d) (central_lcomb R s B S c)"
    unfolding central_lcomb_def
    by (rule scalar.S.finsum_rdistr[OF fin scalar_closed lcomb_terms_closed[OF B], symmetric])
  finally show ?thesis .
qed

lemma lcomb_single:
  assumes uS: "u \<in> S" and fin: "finite S" and B: "B \<in> S \<rightarrow> carrier R"
  shows "central_lcomb R s B S (\<lambda>v. if v=u then c else 0) = monoid.mult R (s c) (B u)"
proof -
  have terms: "(\<lambda>v. monoid.mult R (s c) (B v)) \<in> S \<rightarrow> carrier R"
    by (rule lcomb_terms_closed[OF B])
  have cond: "(\<lambda>v. if u=v then monoid.mult R (s c) (B v) else ring.zero R) \<in> S \<rightarrow> carrier R"
    using terms by (auto simp only: Pi_def intro: scalar.S.zero_closed split: if_splits)
  have "central_lcomb R s B S (\<lambda>v. if v=u then c else 0) =
    finsum R (\<lambda>v. if u=v then monoid.mult R (s c) (B v) else ring.zero R) S"
    unfolding central_lcomb_def
  proof (rule scalar.S.finsum_cong'[OF refl cond])
    fix v assume vS: "v \<in> S"
    have Bv: "B v \<in> carrier R" using B vS by (simp add: Pi_def)
    show "monoid.mult R (s (if v=u then c else 0)) (B v) =
      (if u=v then monoid.mult R (s c) (B v) else ring.zero R)"
      by (cases "u=v")
         (simp_all only: if_True if_False eq_commute scalar_zero scalar.S.l_null[OF Bv] simp_thms)
  qed
  also have "... = monoid.mult R (s c) (B u)"
    by (rule scalar.S.finsum_singleton[OF uS fin terms])
  finally show ?thesis .
qed

lemma lcomb_extend:
  assumes fin: "finite T" and ST: "S \<subseteq> T" and B: "B \<in> T \<rightarrow> carrier R"
    and outside: "\<And>u. u \<in> T-S \<Longrightarrow> c u = 0"
  shows "central_lcomb R s B S c = central_lcomb R s B T c"
  unfolding central_lcomb_def finsum_def
proof (rule comm_monoid.finprod_mono_neutral_cong_left[OF scalar.S.a_comm_monoid fin ST])
  show "\<And>u. u \<in> T-S \<Longrightarrow> monoid.mult R (s (c u)) (B u) = monoid.one (add_monoid R)"
    using outside B
      by (auto simp only: Pi_def scalar_zero monoid_record_simps intro: scalar.S.l_null)
  show "\<And>u. u \<in> S \<Longrightarrow> monoid.mult R (s (c u)) (B u) = monoid.mult R (s (c u)) (B u)" by (rule refl)
  show "(\<lambda>u. monoid.mult R (s (c u)) (B u)) \<in> T \<rightarrow> carrier (add_monoid R)"
    using lcomb_terms_closed[OF B, of c] by (simp only: monoid_record_simps)
qed

lemma lcomb_restrict_support:
  assumes "finite S" "B \<in> S \<rightarrow> carrier R" "{u. c u \<noteq> 0} \<subseteq> S"
  shows "central_lcomb R s B S c = central_lcomb R s B {u. c u \<noteq> 0} c"
  by (rule lcomb_extend[OF assms(1,3,2), symmetric]) auto

end

section \<open>Quotient Scalar Ring\<close>

text \<open>These carrier facts are derived directly from the quotient projection
and coset definition. They avoid an unnecessary dependency on the concrete
evaluation locale when proving relation-only normal spanning.\<close>

lemma quotient_projection_closed:
  "abstract_mk f \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (rule ring_hom_closed[OF abstract_mk_ring_hom])
     (simp only: free_ring_simps UNIV_I)
lemma quotient_representative:
  assumes "z \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  shows "\<exists>f. z = abstract_mk f"
  using assms by (auto simp: abstract_weyl_ring_def FactRing_def A_RCOSETS_def' abstract_mk_def)
lemma quotient_X_closed:
  "abstract_X \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (simp only: abstract_X_def quotient_projection_closed)
lemma quotient_Y_closed:
  "abstract_Y \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (simp only: abstract_Y_def quotient_projection_closed)
lemma quotient_scalar_closed:
  "abstract_scalar c \<in> carrier abstract_weyl_ring"
  by (simp only: abstract_scalar_def quotient_projection_closed)
lemma quotient_scalar_central:
  assumes "z \<in> carrier (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  shows "monoid.mult abstract_weyl_ring (abstract_scalar c) z =
    monoid.mult abstract_weyl_ring z (abstract_scalar c)"
proof -
  obtain f where z: "z = abstract_mk f" using quotient_representative[OF assms] by blast
  show ?thesis by (simp only: z abstract_scalar_def abstract_mk_mult[symmetric] free_scalar_central)
qed

lemma abstract_scalar_zero:
  "abstract_scalar 0 = ring.zero (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (simp only: abstract_scalar_def free_scalar_zero abstract_mk_zero)
lemma abstract_scalar_one:
  "abstract_scalar 1 = monoid.one (abstract_weyl_ring :: 'k::field weyl_free set ring)"
  by (simp only: abstract_scalar_def free_scalar_one abstract_mk_one)
lemma abstract_scalar_add:
  "abstract_scalar (a+b) = ring.add abstract_weyl_ring (abstract_scalar a) (abstract_scalar b)"
  by (simp only: abstract_scalar_def free_scalar_add abstract_mk_add)
lemma abstract_scalar_mult:
  "abstract_scalar (a*b) = monoid.mult abstract_weyl_ring (abstract_scalar a) (abstract_scalar b)"
  by (simp only: abstract_scalar_def free_scalar_mult abstract_mk_mult)

lemma abstract_scalar_hom:
  "abstract_scalar \<in> ring_hom (nc_type_ring :: 'k::field ring) abstract_weyl_ring"
proof (rule ring_hom_memI)
  show "\<And>x. x \<in> carrier (nc_type_ring :: 'k ring) \<Longrightarrow> abstract_scalar x \<in> carrier abstract_weyl_ring"
    by (rule quotient_scalar_closed)
  show "\<And>x y. x \<in> carrier (nc_type_ring :: 'k ring) \<Longrightarrow> y \<in> carrier nc_type_ring \<Longrightarrow>
    abstract_scalar (monoid.mult nc_type_ring x y) =
    monoid.mult abstract_weyl_ring (abstract_scalar x) (abstract_scalar y)"
    by (simp only: nc_type_ring_def ring_record_simps abstract_scalar_mult)
  show "\<And>x y. x \<in> carrier (nc_type_ring :: 'k ring) \<Longrightarrow> y \<in> carrier nc_type_ring \<Longrightarrow>
    abstract_scalar (ring.add nc_type_ring x y) =
    ring.add abstract_weyl_ring (abstract_scalar x) (abstract_scalar y)"
    by (simp only: nc_type_ring_def ring_record_simps abstract_scalar_add)
  show "abstract_scalar (monoid.one (nc_type_ring :: 'k ring)) = monoid.one abstract_weyl_ring"
    by (simp only: nc_type_ring_def ring_record_simps abstract_scalar_one)
qed

lemma abstract_central_scalar_ring:
  "central_scalar_ring (abstract_weyl_ring :: 'k::field weyl_free set ring) abstract_scalar"
proof -
  have hom: "ring_hom_ring (nc_type_ring :: 'k ring) abstract_weyl_ring abstract_scalar"
    by (rule ring_hom_ringI2[OF nc_type_ring_is_ring abstract_weyl_ring_is_ring abstract_scalar_hom])
  show ?thesis
    by (rule central_scalar_ring.intro[OF hom]; rule central_scalar_ring_axioms.intro)
       (rule quotient_scalar_central)
qed

end
