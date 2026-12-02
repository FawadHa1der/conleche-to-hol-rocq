(** The outer operation dependency vector is an ordered list of physical
    name handles stored beyond the closure target/work-stack slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPrepareUsedMeaning AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistNamesFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLPrepareUsedMeaning AguaLHoistFrame AguaLHoistNoteOutside.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistGroundVector.
Record GroundVector m base count stack total(grounds:list Name):Prop:={
 vector_count:U count=Z.of_nat(List.length grounds);
 vector_room:U base+U count<=wordModulus;
 vector_after:U stack+U total<=U base;
 vector_names:forall position name,nth_error grounds position=Some name->
  FrontNameMeaning m(readWord m(tier0 200)(add base(W(Z.of_nat position))))name
}.
Theorem frame names before after target stack total base count grounds:
 NameStores names before->HoistFrame before after->Outside target stack total before after->
 GroundVector before base count stack total grounds->GroundVector after base count stack total grounds.
Proof.
 intros Names Frame Outside[Count Room Above Meanings];constructor;try assumption.
 intros position name Found.
 assert(Bound:(position<List.length grounds)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(Position:U(W(Z.of_nat position))=Z.of_nat position)by(apply(preparation_index_unsigned count position);rewrite Count;lia).
 assert(Address:U(add base(W(Z.of_nat position)))=U base+Z.of_nat position).
 { rewrite add_unsigned,Position;apply Z.mod_small;pose proof(U_range base);rewrite Count in Room;lia. }
 rewrite(Outside(add base(W(Z.of_nat position))))by(right;rewrite Address;lia).
 exact(AguaLHoistNamesFrame.name names before after _ name Frame Names(Meanings position name Found)).
Qed.
Theorem read m base count stack total grounds position sourcePosition name:
 GroundVector m base count stack total grounds->U position=Z.of_nat sourcePosition->nth_error grounds sourcePosition=Some name->
 FrontNameMeaning m(readWord m(tier0 200)(add base position))name.
Proof.
 intros Vector Position Found;assert(Word:position=W(Z.of_nat sourcePosition))by(rewrite <-Position;symmetry;apply W_U).
 rewrite Word;exact(vector_names _ _ _ _ _ _ Vector sourcePosition name Found).
Qed.
End AguaLHoistGroundVector.
Print Assumptions AguaLHoistGroundVector.frame.
