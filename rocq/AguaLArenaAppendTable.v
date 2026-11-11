(** Appending a fresh logical key preserves the ordered record/map bijection. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemaIndex AguaLArenaTable.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemaIndex AguaLArenaTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendTable.
Local Opaque U W.
Lemma node_push_cases A (xs:list A) a n out : nth_error (xs++[a]) n=Some out ->
  (n<List.length xs)%nat /\ nth_error xs n=Some out \/ n=List.length xs /\ out=a.
Proof.
  intro At; destruct (lt_dec n (List.length xs)) as [Inside|Outside].
  - left; split; [exact Inside|rewrite nth_error_app1 in At by exact Inside; exact At].
  - rewrite nth_error_app2 in At by lia.
    destruct (n-List.length xs)%nat eqn:Diff; [inversion At; right; split; [lia|reflexivity]|].
    cbn [nth_error] in At; rewrite nth_error_nil in At; discriminate.
Qed.
Lemma node_push_last A (xs:list A) a : nth_error (xs++[a]) (List.length xs)=Some a.
Proof. rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity. Qed.
Theorem append_table_maps A D k s eq (tb:table A (handle k) D) t c key dd :
  SchemaWF s -> EqbLaw eq -> U t<2 -> U c<nodeCapacity s -> U c=Z.of_nat (List.length (nodes tb)) ->
  (forall i a,nth_error (nodes tb) (Z.to_nat (U i))=Some a -> find eq tb a=Some (decode (makeHandle s t i))) ->
  (forall a h,find eq tb a=Some h -> nth_error (nodes tb) (Z.to_nat (index h))=Some a) ->
  find eq tb key=None ->
  (forall i a,nth_error (nodes (push eq tb key dd (decode (makeHandle s t c)))) (Z.to_nat (U i))=Some a ->
    find eq (push eq tb key dd (decode (makeHandle s t c))) a=Some (decode (makeHandle s t i))) /\
  (forall a h,find eq (push eq tb key dd (decode (makeHandle s t c))) a=Some h ->
    nth_error (nodes (push eq tb key dd (decode (makeHandle s t c)))) (Z.to_nat (index h))=Some a).
Proof.
  intros WF Law T C Count Forward Back Miss; split.
  - intros i a At; rewrite push_nodes in At.
    destruct (node_push_cases A (nodes tb) key (Z.to_nat (U i)) a At) as [[Inside Old]|[Last Same]].
    + rewrite find_push by exact Law; assert (Different:a<>key).
      { intro Same; subst a; pose proof (Forward i key Old) as Found; rewrite Miss in Found; discriminate. }
      rewrite (eqb_different Law Different); exact (Forward i a Old).
    + subst a; assert (Index:i=c).
      { apply U_injective; pose proof (U_range i); lia. }
      subst i; rewrite find_push by exact Law; rewrite (eqb_refl Law key); reflexivity.
  - intros a h At; rewrite find_push in At by exact Law; rewrite push_nodes.
    destruct (eq a key) eqn:Eq.
    + apply Law in Eq; subst a; injection At as Same; subst h.
      rewrite schema_handle_index by assumption; rewrite Count,Nat2Z.id; apply node_push_last.
    + pose proof (Back a h At) as Old.
      rewrite nth_error_app1; [exact Old|apply nth_error_Some; rewrite Old; discriminate].
Qed.
End AguaLArenaAppendTable.
