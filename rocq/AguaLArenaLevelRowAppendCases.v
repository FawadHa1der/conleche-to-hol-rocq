(** A successful view after a real table push is exactly an old view or
    the newly appended row, including the selected metadata projection. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaAppendTable AguaLArenaLevelGraph.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaColumns
  AguaLArenaAppendTable AguaLArenaLevelGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelRowAppendCases.
Definition rowView A (tb:table A (handle LevelKind) word) (wrap:A->levelNode) (project:word->word) i :=
  option_map (fun a=>(wrap a,project (derivedAt A (handle LevelKind) word (W 0) tb i)))
    (nth_error (nodes tb) i).
Local Opaque U W.
Theorem row_view_append_cases A tb wrap project eq key dd h i node d :
  List.length (derived tb)=List.length (nodes tb) ->
  rowView A (push eq tb key dd h) wrap project i=Some (node,d) ->
  rowView A tb wrap project i=Some (node,d) \/ node=wrap key /\ d=project dd.
Proof.
  intros Size View; unfold rowView in View.
  destruct (nth_error (nodes (push eq tb key dd h)) i) as [x|] eqn:At; [|discriminate].
  cbn [push nodes] in At; destruct (node_push_cases A (nodes tb) key i x At) as [[Inside Old]|[Last Same]].
  - left; unfold rowView; rewrite Old.
    assert (D:derivedAt A (handle LevelKind) word (W 0) (push eq tb key dd h) i=
              derivedAt A (handle LevelKind) word (W 0) tb i).
    { unfold derivedAt; cbn [push derived]; apply app_nth1; lia. }
    now rewrite D in View.
  - subst i x; right.
    assert (D:derivedAt A (handle LevelKind) word (W 0) (push eq tb key dd h) (List.length (nodes tb))=dd).
    { unfold derivedAt; cbn [push derived]; rewrite app_nth2 by lia.
      rewrite Size,Nat.sub_diag; reflexivity. }
    rewrite D in View; inversion View; subst; split; reflexivity.
Qed.
Print Assumptions row_view_append_cases.
End AguaLArenaLevelRowAppendCases.
