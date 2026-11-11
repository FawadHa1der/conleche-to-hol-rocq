(** Logical nullary cons protocol and its handle/store correspondence with
    all actual source outcomes. The zero/nanon schema has tag zero and is narrow. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema
  AguaLArenaTable AguaLArenaNullaryAppend AguaLArenaNullaryInternOutcome.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema
  AguaLArenaTable AguaLArenaNullaryAppend AguaLArenaNullaryInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternModel.
Definition NullaryShape schema := wideRecords schema=false /\ HU (constructorTag schema)=0.
Theorem nullary_handle_zero schema i : NullaryShape schema -> makeHandle schema (W 0) i=add (W 0) i.
Proof. intros [Wide Tag]; unfold makeHandle,narrowWord; rewrite Wide,Tag; reflexivity. Qed.
Theorem nullary_handle_one schema i : NullaryShape schema -> makeHandle schema (W 1) i=add (W 2147483648) i.
Proof. intros [Wide Tag]; unfold makeHandle,narrowWord; rewrite Wide,Tag; reflexivity. Qed.
Definition nullaryInternModel A D kind schema (key:A) dd (on:bool) (persistent scratch:table A (handle kind) D) :=
  match find (fun _ _=>true) persistent key with
  | Some h=>(h,persistent,scratch)
  | None=>if on then
      match find (fun _ _=>true) scratch key with
      | Some h=>(h,persistent,scratch)
      | None=>let h:=decode (makeHandle schema (W 1) (W 0)) in
          (h,persistent,push (fun _ _=>true) scratch key dd h)
      end
    else let h:=decode (makeHandle schema (W 0) (W 0)) in
      (h,push (fun _ _=>true) persistent key dd h,scratch)
  end.
Local Opaque U W.
Theorem nullary_intern_model A D kind schema key dd m on persistent scratch value final :
  NullaryShape schema -> NullaryStore A D kind schema m on persistent scratch ->
  NullaryInternOutcome A D kind schema key dd m on persistent scratch value final ->
  let '(h,persistent',scratch'):=nullaryInternModel A D kind schema key dd on persistent scratch in
  decode value=h /\ NullaryStore A D kind schema final on persistent' scratch'.
Proof.
  intros Shape Rel [Hit|[Hit|[Push|Push]]]; unfold nullaryInternModel.
  - destruct Hit as [i [Value [Found Memory]]]; rewrite Found; subst value final; split; [|exact Rel].
    rewrite nullary_handle_zero by exact Shape; reflexivity.
  - destruct Hit as [Miss [On [i [Value [Found Memory]]]]]; subst on; rewrite Miss,Found;
      subst value final; split; [|exact Rel].
    rewrite nullary_handle_one by exact Shape; reflexivity.
  - destruct Push as [Miss [On [Value Updated]]]; subst on; rewrite Miss; subst value; split; [|exact Updated].
    rewrite nullary_handle_zero,add_zero by exact Shape; reflexivity.
  - destruct Push as [Miss [On [MissS [Value Updated]]]]; subst on; rewrite Miss,MissS;
      subst value; split; [|exact Updated].
    rewrite nullary_handle_one,add_zero by exact Shape; reflexivity.
Qed.
Print Assumptions nullary_intern_model.
End AguaLArenaNullaryInternModel.
