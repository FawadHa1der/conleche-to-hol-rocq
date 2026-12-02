(** Checked output writes preserve all source bucket cells, including the
    exact post-write linked-list readbacks used by later emission calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLBceState
 AguaLPinVectorWrites AguaLPinVectorRead AguaLHoistBucketGeometry AguaLHoistBucketState AguaLHoistEmissionFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLBceState
 AguaLPinVectorWrites AguaLPinVectorRead AguaLHoistBucketGeometry AguaLHoistBucketState AguaLHoistEmissionFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketOutputFrame.
Local Opaque U W add readWord set64.
Theorem writes_sizes out offset values before after:
 Writes out offset values before after->List.length(words after(tier0 200))=List.length(words before(tier0 200)).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun,size_set64;reflexivity]. Qed.
Theorem writes_before out offset values before after:
 Writes out offset values before after->U out+Z.of_nat(offset+List.length values)<=wordModulus->Before out before after.
Proof.
 intros Run Small query Below;apply(AguaLPinVectorRead.outside out offset values before after query Run).
 intros position Inside Equal;apply(f_equal U)in Equal;rewrite address_unsigned in Equal;lia.
Qed.
Theorem state out before after target heads tails next total targets processed:
 BucketState before target heads tails next total targets processed->U next+U total<=U out->
 Before out before after->List.length(words after(tier0 200))=List.length(words before(tier0 200))->
 BucketState after target heads tails next total targets processed.
Proof.
 intros[Geometry Count Processed Targets Heads Tails Links] Separate Frame Sizes.
 destruct Geometry as[TH HT TN Small Room].
 assert(Read:forall base position,U base+U total<=U out->(position<List.length targets)%nat->
  readWord after(tier0 200)(add base(W(Z.of_nat position)))=readWord before(tier0 200)(add base(W(Z.of_nat position)))).
 { intros base position Before Inside;apply Frame;apply(input_address base out(List.length targets)position);[rewrite <-Count;exact Before|exact Inside]. }
 constructor.
 - constructor;try assumption;rewrite Sizes;exact Room.
 - exact Count.
 - exact Processed.
 - intros position slot Found;rewrite(Read target position).
   + exact(Targets position slot Found).
   + pose proof(U_range total);lia.
   + apply nth_error_Some;rewrite Found;discriminate.
 - intros position Inside;rewrite(Read heads position);[exact(Heads position Inside)|pose proof(U_range total);lia|exact Inside].
 - intros position previous Inside Last;rewrite(Read tails position);[exact(Tails position previous Inside Last)|pose proof(U_range total);lia|exact Inside].
 - intros position Inside;rewrite(Read next position);[exact(Links position Inside)|exact Separate|exact Inside].
Qed.
Theorem writes out offset values before after target heads tails next total targets processed:
 BucketState before target heads tails next total targets processed->U next+U total<=U out->
 Writes out offset values before after->U out+Z.of_nat(offset+List.length values)<=wordModulus->
 BucketState after target heads tails next total targets processed.
Proof.
 intros State Separate Run Small;apply(state out before after target heads tails next total targets processed State Separate).
 - exact(writes_before out offset values before after Run Small).
 - exact(writes_sizes out offset values before after Run).
Qed.
End AguaLHoistBucketOutputFrame.
Print Assumptions AguaLHoistBucketOutputFrame.writes.
