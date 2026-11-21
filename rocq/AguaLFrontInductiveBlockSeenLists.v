(** Each actual block list publication extends typed metadata and retains both
    other lists through their physical lifetime, independent of field order. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSeenUpdate
 AguaLFrontInductiveBlockLifetime AguaLFrontInductiveNestedEnvironment.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveBlockStored AguaLFrontInductiveBlockSeenUpdate
 AguaLFrontInductiveBlockLifetime AguaLFrontInductiveNestedEnvironment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockSeenLists.
Definition blockSetCtors(record:BlockState)(values:list IndCtorRec):BlockState:=let '(_,rs,ts):=record in(values,rs,ts).
Definition blockSetRecs(record:BlockState)(values:list IndRecRec):BlockState:=let '(cs,_,ts):=record in(cs,values,ts).
Definition blockSetTypes(record:BlockState)(values:list IndTypeRec):BlockState:=let '(cs,rs,_):=record in(cs,rs,values).
Theorem block_seen_ctors m final base seen record values:
 BlockSeen m base seen record->NestedPreserved m final base(W 6)->BlockValueStored final base 1(BlockConstructors values)->
 (forall other,U other<6->(U other<2\/4<=U other)->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 BlockSeen final base(Nat.lor seen 2)(blockSetCtors record values).
Proof.
 intros Seen Preserved New Other;destruct record as[[cs rs]ts].
 apply(block_seen_update m final base seen(cs,rs,ts)(blockSetCtors(cs,rs,ts)values)1);[lia|exact Seen|exact New|].
 intros other Bound Different Old;destruct other as[|[|[|[|[|other]]]]];try lia;try exact I.
 all:match goal with|-BlockFieldStored _ _ ?i _=>
 apply(block_value_transport m final base i(blockFieldValue(cs,rs,ts)i)Preserved)end.
 all:first[exact Old|apply Other;vm_compute;intuition discriminate].
Qed.
Theorem block_seen_recs m final base seen record values:
 BlockSeen m base seen record->NestedPreserved m final base(W 6)->BlockValueStored final base 3(BlockRecursors values)->
 (forall other,U other<4->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 BlockSeen final base(Nat.lor seen 8)(blockSetRecs record values).
Proof.
 intros Seen Preserved New Other;destruct record as[[cs rs]ts].
 apply(block_seen_update m final base seen(cs,rs,ts)(blockSetRecs(cs,rs,ts)values)3);[lia|exact Seen|exact New|].
 intros other Bound Different Old;destruct other as[|[|[|[|[|other]]]]];try lia;try exact I.
 all:match goal with|-BlockFieldStored _ _ ?i _=>
 apply(block_value_transport m final base i(blockFieldValue(cs,rs,ts)i)Preserved)end.
 all:first[exact Old|apply Other;vm_compute;intuition discriminate].
Qed.
Theorem block_seen_types m final base seen record values:
 BlockSeen m base seen record->NestedPreserved m final base(W 6)->BlockValueStored final base 4(BlockTypes values)->
 (forall other,2<=U other<6->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 BlockSeen final base(Nat.lor seen 16)(blockSetTypes record values).
Proof.
 intros Seen Preserved New Other;destruct record as[[cs rs]ts].
 apply(block_seen_update m final base seen(cs,rs,ts)(blockSetTypes(cs,rs,ts)values)4);[lia|exact Seen|exact New|].
 intros other Bound Different Old;destruct other as[|[|[|[|[|other]]]]];try lia;try exact I.
 all:match goal with|-BlockFieldStored _ _ ?i _=>
 apply(block_value_transport m final base i(blockFieldValue(cs,rs,ts)i)Preserved)end.
 all:first[exact Old|apply Other;vm_compute;intuition discriminate].
Qed.
End AguaLFrontInductiveBlockSeenLists.
Print Assumptions AguaLFrontInductiveBlockSeenLists.block_seen_types.
