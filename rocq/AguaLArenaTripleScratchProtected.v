(** Complete scratch interning branch through its real find and push calls,
    including the insertion path that may grow and rehash the table. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaPairContracts AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
  AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode AguaLArenaTripleInternControl AguaLArenaTripleInternFind AguaLArenaTripleInternPush AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaTriplePushCommandProtected AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey
  AguaLArenaPairContracts AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternFind AguaLArenaTripleInternPush AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaTriplePushCommandProtected AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleScratchProtected.
Local Opaque U W tripleProbe fnvTriple.
Theorem triple_scratch_protected kind p fuel findName pushName sb s on persistent scratch r final :
   locals s 3=fnvTriple(locals s 0)(locals s 1)(locals s 2) ->
  TripleFits kind(locals s 0)(locals s 1)(locals s 2)->
  TripleStore kind (heap s) on persistent scratch ->
  lookup p findName=Some (exactTripleFind kind) -> lookup p pushName=Some (completeTriplePush kind) ->
  step p (exec p fuel) (tripleScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame(tripleExprConstructor kind)(heap s)(heap final).
Proof.
  intros Hash Fit Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold tripleScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (tripleFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (triple_find_call kind p fuel findName (W 1) s scratch signal mid
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite triple_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|apply store_frame_refl].
  - rewrite triple_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [5%nat;6%nat;7%nat;8%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (triplePushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:tripleProbe kind(heap ready)(W 1)(locals ready 0)(locals ready 1)(locals ready 2)=
      [W 0;W 0;locals ready 7;d]) by (symmetry; exact Probe).
    destruct(triple_push_command_protected kind p pushName fuel ready(W 1)d signal after
      ltac:(change(1<2);reflexivity) Layout1 MissProbe PushLookup Push)as[Signal Frame].
    subst signal;rewrite triple_return in Run;injection Run as Signal Output;subst r final.
    exists(add sb(locals after 6));exact(conj eq_refl Frame).
Qed.
Print Assumptions triple_scratch_protected.
End AguaLArenaTripleScratchProtected.
