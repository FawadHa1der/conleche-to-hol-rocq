(** The concrete schema handle encodes the appended node's exact index. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSchemaIndex.
Local Opaque U W.
Theorem schema_handle_index k s t c : SchemaWF s -> U t<2 -> U c<nodeCapacity s ->
  index (@decode k (makeHandle s t c))=U c.
Proof.
  intros WF T C; unfold makeHandle,nodeCapacity in *; destruct (wideRecords s).
  - exact (proj2 (proj2 (proj2 (decoded_wide_fields k t c T C)))).
  - assert (Tag:U (W (HU (constructorTag s)))<16).
    { rewrite U_W,Z.mod_small; [exact (tag_bound s WF)|].
      pose proof (HU_range (constructorTag s)); unfold wordModulus,hmodulus in *; lia. }
    exact (proj2 (proj2 (proj2 (decoded_narrow_fields k (W (HU (constructorTag s))) t c Tag T C)))).
Qed.
End AguaLArenaSchemaIndex.
