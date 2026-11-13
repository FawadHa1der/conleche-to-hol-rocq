(** Name components read the actual tier-tagged pool, one UTF-8 byte per
    word. This is a concrete finite read, with successful slice bounds
    and byte validity to be discharged by each source operation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePoolBytes.
Definition namePoolBytes m offset length :=
  List.map (fun i=>Z.to_nat (U (poolRead m (add offset (W (Z.of_nat i)))))) (seq 0 (Z.to_nat (U length))).
Theorem name_pool_bytes_length m offset length :
  List.length (namePoolBytes m offset length)=Z.to_nat (U length).
Proof. unfold namePoolBytes; now rewrite length_map,length_seq. Qed.
Local Opaque U W.
Theorem name_pool_read_frame m mf :
  words mf (tier0 0)=words m (tier0 0) -> words mf (Tiered 0 true)=words m (Tiered 0 true) ->
  forall address,poolRead mf address=poolRead m address.
Proof.
  intros Low High address; unfold tier0 in Low; unfold poolRead,readWord,tierA.
  destruct (negb (Z.eqb (Z.land (U (poolTier address)) 1) 0)); [now rewrite High|now rewrite Low].
Qed.
Theorem name_pool_bytes_frame m mf offset length :
  words mf (tier0 0)=words m (tier0 0) -> words mf (Tiered 0 true)=words m (Tiered 0 true) ->
  namePoolBytes mf offset length=namePoolBytes m offset length.
Proof.
  intros Low High; unfold namePoolBytes; apply map_ext; intro i.
  now rewrite (name_pool_read_frame m mf Low High).
Qed.
Print Assumptions name_pool_bytes_frame.
End AguaLArenaNamePoolBytes.
