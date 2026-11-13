(** A real fresh nullary allocation is visible as the anonymous-name constructor. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphAppend
  AguaLArenaNameFreshView AguaLArenaAnonCallObservation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphAppend
  AguaLArenaNameFreshView AguaLArenaAnonCallObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonFreshDenotation.
Local Opaque U W.
Theorem anon_after_denotes graph m scratch dd :
  NameObserved graph m ->
  count (constructorSchema CAnon) m (nameTierWord scratch)=W 0 ->
  (scratch=true -> nameScratchOpen graph=true) ->
  NameDenotes (anonAfter graph scratch dd)
    (makeHandle (constructorSchema CAnon) (nameTierWord scratch) (W 0)) NameAnon.
Proof.
  intros Obs Empty Open.
  assert (Count:U (W 0)=Z.of_nat (nameNodeCount (nameSelectedRows graph scratch) NodeAnon)).
  { rewrite <-Empty; destruct Obs as [_ [P S]]; destruct scratch;
      [exact (anon_count _ _ _ S)|exact (anon_count _ _ _ P)]. }
  apply denotes_anon.
  exact (append_name_fresh graph scratch NodeAnon dd
    (decode (makeHandle (constructorSchema CAnon) (nameTierWord scratch) (W 0))) (W 0)
    Count ltac:(reflexivity) Open).
Qed.
Print Assumptions anon_after_denotes.
End AguaLArenaAnonFreshDenotation.
