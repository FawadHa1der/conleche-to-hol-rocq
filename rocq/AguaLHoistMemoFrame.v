(** Actual hoist memo clear, growth, and complete fresh insertion preserve
    all frontend arrays and control words identified by HoistFrame. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowthFrame
 AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLArenaMemoFreshMemory AguaLArenaMemoRehashModel
 AguaLArenaMemoRehashFrame AguaLArenaMemoGrowModel AguaLHoistFrame.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowthFrame
 AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLArenaMemoFreshMemory AguaLArenaMemoRehashModel
 AguaLArenaMemoRehashFrame AguaLArenaMemoGrowModel AguaLHoistFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoFrame.
Theorem clear schema m:
 73<=U(memoControl schema)->73<=U(add(memoControl schema)(W 1))->HoistFrame m(memoClearMemory schema m).
Proof.
 intros First Next;unfold memoClearMemory;eapply trans;[apply control_write;exact First|apply control_write;exact Next].
Qed.
Theorem growth_frame array m final:(75<=array)%nat->GrowthFrame(tier0 array)m final->HoistFrame m final.
Proof.
 intros High Frame;constructor.
 - intros a Low Other;apply(growth_words _ _ _ Frame);intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia.
 - apply(growth_sizes _ _ _ Frame).
 - intros i Low;unfold readWord;rewrite(growth_words _ _ _ Frame);[reflexivity|intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;lia].
 - apply(growth_bytes _ _ _ Frame).
Qed.
Theorem fresh schema m slot epoch key1 key2 value count:
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->
 HoistFrame m(memoFreshMemory schema m slot epoch key1 key2 value count).
Proof.
 intros Array Control;unfold memoFreshMemory,memoFreshHead.
 eapply trans;[|apply array_write;exact Array].
 eapply trans;[|apply control_write;exact Control].
 eapply trans;[|apply array_write;exact Array].
 eapply trans;[apply array_write;exact Array|apply array_write;exact Array].
Qed.
Theorem grow_memory schema m epoch base count live:
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->
 HoistFrame m(memoGrowMemory schema m epoch base count live).
Proof.
 intros Array Control;unfold memoGrowMemory.
 eapply trans;[|apply control_write;exact Control].
 eapply trans;[|apply array_write;exact Array].
 eapply trans;[apply array_write;exact Array|apply array_write;exact Array].
Qed.
Local Opaque U W eqb mul add evalBin memoRehash.
Theorem grow schema epoch base count m final moved:
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->
 memoGrowAt schema epoch base count m=Some(final,moved)->HoistFrame m final.
Proof.
 intros Array Control Run;unfold memoGrowAt in Run;destruct(eqb(mul count(W 2))(W 0));[discriminate|].
 destruct(U(evalBin BShr(len64 m(tier0(memoArray schema)))(W 2))<?U(add(add base count)(mul count(W 2))));[discriminate|].
 destruct(memoRehash(memoArray schema)epoch(add base count)(mul count(W 2))base(W 0)m)as[[middle live]|]eqn:Rehash;[|discriminate].
 injection Run as Final Moved;subst final moved;eapply trans.
 - apply(growth_frame(memoArray schema)m middle Array);eapply memo_rehash_frame;exact Rehash.
 - apply grow_memory;assumption.
Qed.
End AguaLHoistMemoFrame.
Print Assumptions AguaLHoistMemoFrame.grow.
