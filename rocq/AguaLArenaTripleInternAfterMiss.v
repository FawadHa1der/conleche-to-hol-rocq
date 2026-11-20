(** The actual branch after a persistent miss or a source skip. A persistent
    probe result is needed only on the closed-scratch insertion path. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternPush AguaLArenaTripleInternScratch AguaLArenaTripleInternOutcome AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternPush AguaLArenaTripleInternScratch AguaLArenaTripleInternOutcome AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleInternAfterMiss.
Local Opaque U W tripleProbe fnvTriple.
Theorem triple_after_miss kind p fuel findName pushName pb sb s on persistent scratch r final dd :
   locals s 3=fnvTriple(locals s 0)(locals s 1)(locals s 2) ->
  TripleFits kind(locals s 0)(locals s 1)(locals s 2)->
  TripleStore kind (heap s) on persistent scratch ->
  lookup p findName=Some (exactTripleFind kind) -> lookup p pushName=Some (completeTriplePush kind) ->
  tripleChoice kind on persistent (locals s 0,locals s 1,locals s 2)=None ->
  (on=false -> exists d,tripleProbe kind(heap s)(W 0)(locals s 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 7;d]) ->
  step p (exec p fuel) (Seq (Ite packedOpen (tripleScratch findName pushName sb) Skip)
    (Seq (triplePushCall pushName (W 0)) (tripleReturn pb))) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ TripleInternOutcome kind pb sb (locals s 0,locals s 1,locals s 2) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros Hash Fit Rel FindLookup PushLookup Missing Probe Run.
  pose proof Rel as [_ [Open Rest]].
  cbn [step] in Run; destruct (evalC packedOpen s) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply packed_open_read with (s:=s); assumption).
  subst opened; destruct on.
  - destruct (step p (exec p fuel) (tripleScratch findName pushName sb) s) as [[signal after]|err] eqn:Branch;
      cbn [bind] in Run; [|discriminate].
    destruct (triple_scratch_body kind p fuel findName pushName sb s true persistent scratch signal after dd
      Hash Fit Rel FindLookup PushLookup Branch) as [value [Signal [Hit|Push]]].
    + subst signal; injection Run as Signal Output; subst r final.
      exists value; split; [reflexivity|right; left; exact (conj Missing (conj eq_refl Hit))].
    + subst signal; injection Run as Signal Output; subst r final.
      exists value; split; [reflexivity|right; right; right].
      destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
  - cbn [step bind] in Run.
    destruct (step p (exec p fuel) (triplePushCall pushName (W 0)) s) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    destruct (Probe eq_refl) as [d MissProbe].
    destruct (triple_push_call_persistent kind p fuel pushName s persistent scratch d signal after dd
      Fit Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite triple_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb (count (constructorSchema(tripleExprConstructor kind)) (heap s) (W 0))); split; [reflexivity|right; right; left].
    exact (conj Missing (conj eq_refl (conj eq_refl Updated))).
Qed.
Print Assumptions triple_after_miss.
End AguaLArenaTripleInternAfterMiss.
