(** Derive all clearing-loop bounds from the original TierLayout and the
    successful source setup's actual room check. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowHeadCode
  AguaLArenaGrowHeadState AguaLArenaGrowArithmetic.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowHeadCode
  AguaLArenaGrowHeadState AguaLArenaGrowArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowHeadBounds.
Local Opaque U W add mul sub evalBin.
Theorem grow_head_bounds p k schema s r t :
  TierLayout schema (heap s) (locals s 0) -> step p k (growHead (slotArray schema)) s=Ok (r,t) ->
  r=Normal /\ t=growHeadState (slotArray schema) s /\
  locals t 0=locals s 0 /\
  U (locals t 7)=U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+
    2*U (slotCount (slotArray schema) (heap s) (locals s 0)) /\
  8*U (locals t 8)=2*U (slotCount (slotArray schema) (heap s) (locals s 0)) /\
  U (locals t 7)+8*U (locals t 8)<wordModulus /\
  U (locals t 7)+8*U (locals t 8)<=Z.of_nat (List.length (words (heap t) (tierA (slotArray schema) (locals t 0)))).
Proof.
  intros [Len [Positive [Multiple [Layout Persistent]]]] Run.
  destruct (grow_head_success p k (slotArray schema) s r t Run) as [Signal [State Room]]; subst r t.
  destruct (grow_arithmetic (slotCount (slotArray schema) (heap s) (locals s 0))
    (slotOffset (slotArray schema) (heap s) (locals s 0))
    (Z.of_nat (List.length (words (heap s) (tierA (slotArray schema) (locals s 0)))))
    Len Positive Multiple Layout) as [Double [Quad [Start [End [Available [Cursor [Count Cover]]]]]]].
  change (U (add (slotOffset (slotArray schema) (heap s) (locals s 0))
    (mul (mul (slotCount (slotArray schema) (heap s) (locals s 0)) (W 2)) (W 2)))<=
    U (sub (W (Z.of_nat (List.length (words (heap s) (tierA (slotArray schema) (locals s 0)))))) (W 2))) in Room.
  rewrite End,Available in Room.
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
  assert (X:U (locals (growHeadState (slotArray schema) s) 7)=
    U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+2*U (slotCount (slotArray schema) (heap s) (locals s 0))) by exact Cursor.
  assert (E:8*U (locals (growHeadState (slotArray schema) s) 8)=2*U (slotCount (slotArray schema) (heap s) (locals s 0))).
  { change (8*U (evalBin BShr (slotCount (slotArray schema) (heap s) (locals s 0)) (W 2))=2*U (slotCount (slotArray schema) (heap s) (locals s 0))).
    rewrite Count; exact Cover. }
  split; [exact X|]; split; [exact E|]; rewrite X,E; split; [unfold wordModulus; lia|].
  replace (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+2*U (slotCount (slotArray schema) (heap s) (locals s 0))+2*U (slotCount (slotArray schema) (heap s) (locals s 0))) with
    (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+4*U (slotCount (slotArray schema) (heap s) (locals s 0))) by lia.
  change (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+4*U (slotCount (slotArray schema) (heap s) (locals s 0))<=Z.of_nat (List.length (words (set64 (heap s) (tierA (slotArray schema) (locals s 0))
    (W 0) (sub (mul (slotCount (slotArray schema) (heap s) (locals s 0)) (W 2)) (W 8)))
    (tierA (slotArray schema) (locals s 0))))).
  rewrite size_set64; lia.
Qed.
Print Assumptions grow_head_bounds.
End AguaLArenaGrowHeadBounds.
