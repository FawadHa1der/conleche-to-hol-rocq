(** Exact source membership and duplicate checks on each scan suffix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax AguaLFrontInductiveNestedSource.
Import ListNotations AguaLFrontInductiveNestedSource.
Unset Implicit Arguments.
Module AguaLFrontInductiveDuplicateSource.
Definition namesMemberFrom target names start:=Syntax.Name_mem target(skipn start names).
Definition namesNodupFrom names start:=Syntax.Name_nodup(skipn start names).
Lemma name_comparison_symmetric left right:Syntax.Name_eqb left right=Syntax.Name_eqb right left.
Proof. apply Bool.eq_true_iff_eq;rewrite !Syntax.Name_eqb_eq;split;intro Equal;symmetry;exact Equal. Qed.
Lemma names_member_empty target names start:(List.length names<=start)%nat->namesMemberFrom target names start=false.
Proof. intro Bound;unfold namesMemberFrom;rewrite(suffix_empty _ names start Bound);reflexivity. Qed.
Lemma names_nodup_empty names start:(List.length names<=start)%nat->namesNodupFrom names start=true.
Proof. intro Bound;unfold namesNodupFrom;rewrite(suffix_empty _ names start Bound);reflexivity. Qed.
Lemma names_member_current target names start name:nth_error names start=Some name->
 namesMemberFrom target names start=orb(Syntax.Name_eqb name target)(namesMemberFrom target names(S start)).
Proof.
 intro Found;unfold namesMemberFrom;rewrite(suffix_current _ names start name Found);cbn[Syntax.Name_mem].
 now rewrite name_comparison_symmetric.
Qed.
Lemma names_nodup_current names start name:nth_error names start=Some name->
 namesNodupFrom names start=andb(negb(namesMemberFrom name names(S start)))(namesNodupFrom names(S start)).
Proof. intro Found;unfold namesNodupFrom,namesMemberFrom;rewrite(suffix_current _ names start name Found);reflexivity. Qed.
End AguaLFrontInductiveDuplicateSource.
Print Assumptions AguaLFrontInductiveDuplicateSource.names_nodup_current.
