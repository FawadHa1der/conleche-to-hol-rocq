(** A numeric-name append extends the same recursive name graph. The full
    word number is interpreted exactly as its unsigned natural value. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphAppend
  AguaLArenaNameFreshView AguaLArenaNameDenotationExtension.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphAppend
  AguaLArenaNameFreshView AguaLArenaNameDenotationExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberFreshDenotation.
Definition numberAfter graph m (scratch:bool) pre num dd := appendNameGraph graph scratch (NodeNum pre num) dd
  (decode (makeHandle (constructorSchema CNum) (nameTierWord scratch) (count (constructorSchema CNum) m (nameTierWord scratch)))).
Local Opaque U W.
Theorem number_after_denotes graph m scratch pre num dd parent :
  NameObserved graph m -> NameDenotes graph pre parent ->
  U (count (constructorSchema CNum) m (nameTierWord scratch))<67108864 ->
  (scratch=true -> nameScratchOpen graph=true) ->
  NameDenotes (numberAfter graph m scratch pre num dd)
    (makeHandle (constructorSchema CNum) (nameTierWord scratch) (count (constructorSchema CNum) m (nameTierWord scratch)))
    (NameNum parent (Z.to_nat (U num))).
Proof.
  intros Obs Parent Bound Open; apply denotes_num with (p:=pre) (n:=num).
  - assert (Count:U (count (constructorSchema CNum) m (nameTierWord scratch))=
      Z.of_nat (nameNodeCount (nameSelectedRows graph scratch) (NodeNum pre num))).
    { destruct Obs as [_ [P S]]; destruct scratch;
        [exact (num_count _ _ _ S)|exact (num_count _ _ _ P)]. }
    exact (append_name_fresh graph scratch (NodeNum pre num) dd
      (decode (makeHandle (constructorSchema CNum) (nameTierWord scratch) (count (constructorSchema CNum) m (nameTierWord scratch))))
      (count (constructorSchema CNum) m (nameTierWord scratch)) Count Bound Open).
  - apply name_denotes_append; exact Parent.
Qed.
Print Assumptions number_after_denotes.
End AguaLArenaNumberFreshDenotation.
