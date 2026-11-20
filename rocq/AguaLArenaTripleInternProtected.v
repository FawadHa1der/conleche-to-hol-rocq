(** Complete triple interning through the original conditional
    persistent probe, scratch lookup, checked append and growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternFind AguaLArenaTripleInternOutcome
  AguaLArenaTripleInternControl AguaLArenaTripleInternAfterMiss AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaTripleAfterMissProtected AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaTriplePushInvoke AguaLArenaTripleInternCode
  AguaLArenaTripleInternControl AguaLArenaTripleInternFind AguaLArenaTripleInternOutcome
  AguaLArenaTripleInternControl AguaLArenaTripleInternAfterMiss AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaTripleAfterMissProtected AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleInternProtected.
Local Opaque U W tripleProbe fnvTriple eqb.
Theorem triple_intern_tail_protected kind p fuel findName pushName pb sb s (on:bool) persistent scratch r final :
   locals s 3=fnvTriple(locals s 0)(locals s 1)(locals s 2) ->
  TripleFits kind(locals s 0)(locals s 1)(locals s 2)->
  locals s 4=(if on then tripleSkip kind(locals s 0)(locals s 1)(locals s 2)else W 0) ->
  TripleStore kind (heap s) on persistent scratch ->
  lookup p findName=Some (exactTripleFind kind) -> lookup p pushName=Some (completeTriplePush kind) ->
  step p (exec p fuel) (tripleInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame(tripleExprConstructor kind)(heap s)(heap final).
Proof.
  intros Hash Fit Skip Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold tripleInternTail in Run; cbn [step evalC evalCmp evalE bind] in Run.
  destruct (eqb (locals s 4) (W 0)) eqn:Select; cbn [step bind] in Run.
  - assert (Choice:tripleChoice kind on persistent (locals s 0,locals s 1,locals s 2)=find tripleEq persistent (locals s 0,locals s 1,locals s 2)).
    { unfold tripleChoice; cbn [fst snd]; rewrite <-Skip,Select; reflexivity. }
    destruct (step p (exec p fuel) (tripleFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
      cbn [bind] in Run; [|discriminate].
    destruct (triple_find_call kind p fuel findName (W 0) s persistent signal mid
      Hash FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
    subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
    + rewrite triple_hit_one in Run by reflexivity; cbn [bind] in Run.
      injection Run as Signal Output; subst r final.
      exists (add pb i); split; [reflexivity|apply store_frame_refl].
    + rewrite triple_hit_zero in Run by reflexivity; cbn [bind] in Run.
      set (ready:=setLocs s [5%nat;6%nat;7%nat;8%nat] [W 0;W 0;j;d]) in *.
      apply (triple_after_miss_protected kind p fuel findName pushName pb sb ready on persistent scratch r final
        Hash Fit Rel FindLookup PushLookup).
      * intro Closed; exists d; symmetry; exact Probe.
      * exact Run.
  - apply (triple_after_miss_protected kind p fuel findName pushName pb sb s on persistent scratch r final
      Hash Fit Rel FindLookup PushLookup).
    + intro Closed; subst on; rewrite Skip,X64Words.eqb_refl in Select; discriminate.
    + exact Run.
Qed.
Theorem triple_intern_body_protected kind p fuel findName pushName pb sb s on persistent scratch r final:
 TripleFits kind(locals s 0)(locals s 1)(locals s 2)->TripleStore kind(heap s)on persistent scratch->
 lookup p findName=Some(exactTripleFind kind)->lookup p pushName=Some(completeTriplePush kind)->
 step p(exec p fuel)(tripleInternBody kind findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\ConstructorFrame(tripleExprConstructor kind)(heap s)(heap final).
Proof.
 intros Fit Rel Find Push Run;pose proof Rel as[_[Open Rest]].
 pose proof(triple_intern_prepare kind p(exec p fuel)findName pushName pb sb s on r final Open Run)as Tail.
 destruct on.
 - exact(triple_intern_tail_protected kind p fuel findName pushName pb sb(triplePrepared kind s true)true persistent scratch r final
 eq_refl Fit eq_refl Rel Find Push Tail).
 - exact(triple_intern_tail_protected kind p fuel findName pushName pb sb(triplePrepared kind s false)false persistent scratch r final
 eq_refl Fit eq_refl Rel Find Push Tail).
Qed.
Print Assumptions triple_intern_body_protected.
End AguaLArenaTripleInternProtected.
