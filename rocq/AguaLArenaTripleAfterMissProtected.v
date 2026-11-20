(** The actual branch after a persistent miss or a source skip. A persistent
    probe result is needed only on the closed-scratch insertion path. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternPush AguaLArenaTripleInternScratch AguaLArenaTripleInternOutcome AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaTriplePushCommandProtected AguaLArenaTripleScratchProtected AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternPush AguaLArenaTripleInternScratch AguaLArenaTripleInternOutcome AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaTriplePushCommandProtected AguaLArenaTripleScratchProtected AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleAfterMissProtected.
Local Opaque U W tripleProbe fnvTriple.
Theorem triple_after_miss_protected kind p fuel findName pushName pb sb s on persistent scratch r final :
   locals s 3=fnvTriple(locals s 0)(locals s 1)(locals s 2) ->
  TripleFits kind(locals s 0)(locals s 1)(locals s 2)->
  TripleStore kind (heap s) on persistent scratch ->
  lookup p findName=Some (exactTripleFind kind) -> lookup p pushName=Some (completeTriplePush kind) ->
  (on=false -> exists d,tripleProbe kind(heap s)(W 0)(locals s 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 7;d]) ->
  step p (exec p fuel) (Seq (Ite packedOpen (tripleScratch findName pushName sb) Skip)
    (Seq (triplePushCall pushName (W 0)) (tripleReturn pb))) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame(tripleExprConstructor kind)(heap s)(heap final).
Proof.
  intros Hash Fit Rel FindLookup PushLookup Probe Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  cbn [step] in Run; destruct (evalC packedOpen s) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply packed_open_read with (s:=s); assumption).
  subst opened; destruct on.
  - destruct (step p (exec p fuel) (tripleScratch findName pushName sb) s) as [[signal after]|err] eqn:Branch;
      cbn [bind] in Run; [|discriminate].
    destruct(triple_scratch_protected kind p fuel findName pushName sb s true persistent scratch signal after
      Hash Fit Rel FindLookup PushLookup Branch)as[value[Signal Frame]].
    subst signal;injection Run as Signal Output;subst r final;exists value;exact(conj eq_refl Frame).
  - cbn [step bind] in Run.
    destruct (step p (exec p fuel) (triplePushCall pushName (W 0)) s) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    destruct (Probe eq_refl) as [d MissProbe].
    destruct(triple_push_command_protected kind p pushName fuel s(W 0)d signal after
      ltac:(change(0<2);reflexivity) Layout0 MissProbe PushLookup Push)as[Signal Frame].
    subst signal;rewrite triple_return in Run;injection Run as Signal Output;subst r final.
    exists(add pb(locals after 6));exact(conj eq_refl Frame).
Qed.
Print Assumptions triple_after_miss_protected.
End AguaLArenaTripleAfterMissProtected.
