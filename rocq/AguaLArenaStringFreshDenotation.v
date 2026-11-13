(** A string-name append extends the same recursive name graph. The component
    is the concrete raw list read from its pool slice. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphAppend
  AguaLArenaNameFreshView AguaLArenaNameDenotationExtension.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameGraphAppend
  AguaLArenaNameFreshView AguaLArenaNameDenotationExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringFreshDenotation.
Definition stringAfter graph m (scratch:bool) pre component dd := appendNameGraph graph scratch (NodeStr pre component) dd
  (decode (makeHandle (constructorSchema CStr) (nameTierWord scratch) (count (constructorSchema CStr) m (nameTierWord scratch)))).
Local Opaque U W.
Theorem string_after_denotes graph m scratch pre component dd parent :
  NameObserved graph m -> NameDenotes graph pre parent ->
  U (count (constructorSchema CStr) m (nameTierWord scratch))<67108864 ->
  (scratch=true -> nameScratchOpen graph=true) ->
  NameDenotes (stringAfter graph m scratch pre component dd)
    (makeHandle (constructorSchema CStr) (nameTierWord scratch) (count (constructorSchema CStr) m (nameTierWord scratch)))
    (NameStr parent component).
Proof.
  intros Obs Parent Bound Open; apply denotes_str with (p:=pre) (s:=component).
  - assert (Count:U (count (constructorSchema CStr) m (nameTierWord scratch))=
      Z.of_nat (nameNodeCount (nameSelectedRows graph scratch) (NodeStr pre component))).
    { destruct Obs as [_ [P S]]; destruct scratch;
        [exact (str_count _ _ _ S)|exact (str_count _ _ _ P)]. }
    exact (append_name_fresh graph scratch (NodeStr pre component) dd
      (decode (makeHandle (constructorSchema CStr) (nameTierWord scratch) (count (constructorSchema CStr) m (nameTierWord scratch))))
      (count (constructorSchema CStr) m (nameTierWord scratch)) Count Bound Open).
  - apply name_denotes_append; exact Parent.
Qed.
Print Assumptions string_after_denotes.
End AguaLArenaStringFreshDenotation.
