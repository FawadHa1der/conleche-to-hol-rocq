(** Reconstruct the exact nested ExportC name maps and derive the returned
    flattened count from the actual allocated segment header. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Frontend ExportC X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveMapSource.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveMapSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveListedSource.
Local Opaque U W add sub.
Theorem segment_return_count m output handles:
 WorkReady m 71->WorkSegment m 71 output handles->
 sub(add(readWord m(tier0 71)(W 0))(W 1))output=W(Z.of_nat(List.length handles)).
Proof.
 intros[Small Ready][Positive[Header Cells]];unfold WorkSmall in Small;pose proof(U_range(readWord m(tier0 71)(W 0))).
 apply U_injective;rewrite sub_unsigned,add_unsigned;change(U(W 1))with 1.
 rewrite(Z.mod_small(U(readWord m(tier0 71)(W 0))+1)wordModulus)by lia.
 rewrite U_W;f_equal;lia.
Qed.
Theorem segment_fresh_growth m final output handles:
 U output=U(readWord m(tier0 71)(W 0))+1->WorkSegment final 71 output handles->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0)).
Proof. intros Base[_[Count _]];rewrite Base in Count;lia. Qed.
Theorem listed_lookup_source{A}kind(table:list(nat*A))records listed:
 Forall2(fun record values=>Forall2(fun id value=>table_get table id=Some value)(typeCtors record)values)records listed->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.lookup kind table)(typeCtors record))records=inr listed.
Proof.
 intro Both;induction Both;[reflexivity|].
 cbn[ExportC.mapM];rewrite(mapped_lookup_source kind table(typeCtors x)y H);cbn[ExportC.bind];rewrite IHBoth;reflexivity.
Qed.
End AguaLFrontInductiveListedSource.
Print Assumptions AguaLFrontInductiveListedSource.segment_return_count.
