(** Actual structure-table installation preserves ordered pushes at
    twins, including all duplicate-name and resolution failures. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts SourceIndex SourceIndexTwin SourcePushedFrom
 CachedBlockTail CachedWfPins CachedPointwise CachedRelRun CachedViewGuards.
Unset Implicit Arguments.
Module CachedTwinBlockTables.
Import CachedPointwise.
Theorem structure a b t c lps np nf sort guards cv:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)
 (CachedBlockTail.checkStructProjTable t c lps np nf sort guards cv a)
 (CachedBlockTail.checkStructProjTable t c lps np nf sort guards cv b).
Proof.
 intro Twin;unfold CachedBlockTail.checkStructProjTable.
 apply CachedRelRun.bind_same;[apply reflexive|intro bodies].
 assert(Guards:forallb(fun x=>negb(hasFvar x)&&allLevelParamsDefined lps x&&
 CachedGuards.CachedGuards.constsResolveFP a x&&looseBVarsBounded(np+1)x)bodies=
 forallb(fun x=>negb(hasFvar x)&&allLevelParamsDefined lps x&&
 CachedGuards.CachedGuards.constsResolveFP b x&&looseBVarsBounded(np+1)x)bodies).
 { apply CachedWfPins.all_equal;intro x;rewrite(CachedViewGuards.resolution a b(SourceIndexTwin.find a b Twin));reflexivity. }
 rewrite Guards,(SourceIndexTwin.find a b Twin),(SourceIndexTwin.table a b Twin).
 do 3(apply CachedRelRun.bind_same;[apply reflexive|intro]).
 apply CachedRelRun.pure,SourcePushedFrom.table.
Qed.
Theorem tables shape entries:forall a b,SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedBlockTail.checkBlockTables shape entries a)
 (CachedBlockTail.checkBlockTables shape entries b).
Proof.
 induction entries as[|[ms[ctors sortss]]entries IH];intros a b Twin;[apply CachedRelRun.pure,SourcePushedFrom.reflexive|].
 cbn[CachedBlockTail.checkBlockTables];apply(CachedRelRun.bind _ _ (SourcePushedFrom.Pushed a b)).
 - destruct ctors as[|[cv nf][|c cs]],sortss as[|sorts[|ss rest]];try(apply CachedRelRun.pure,SourcePushedFrom.reflexive).
   destruct(PeanoNat.Nat.eqb(InductiveBlocks.ms_nIdx ms)0);[apply structure;exact Twin|apply CachedRelRun.pure,SourcePushedFrom.reflexive].
 - intros x y Pushed;eapply CachedRelRun.weaken.
   + intros u v Delta;exact(SourcePushedFrom.transitive a b x y u v Pushed Delta).
   + apply IH;exact(SourcePushedFrom.twin a b x y Twin Pushed).
Qed.
End CachedTwinBlockTables.
Print Assumptions CachedTwinBlockTables.tables.
