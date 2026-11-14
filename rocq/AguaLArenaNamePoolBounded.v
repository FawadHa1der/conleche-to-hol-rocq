(** Live string-name records point below the actual allocated pool frontier.
    This additional physical invariant is vacuous for the initialized arena;
    it is separate from the semantic byte equality in NameStringRecord. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaInitialStorage AguaLArenaInitialLevels
  AguaLArenaProtectedObservations AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaInitialStorage AguaLArenaInitialLevels AguaLArenaProtectedObservations
  AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePoolBounded.
Definition NamePoolBounded m := forall t i,U t<2 -> U i<U(count(constructorSchema CStr)m t) ->
  U(field(constructorSchema CStr)m t i(W 1))+U(field(constructorSchema CStr)m t i(W 2))<=U(poolTop m).
Local Opaque word byte U W.
Theorem empty_name_pool_bounded m : NameObserved emptyNameGraph m -> NamePoolBounded m.
Proof.
  intros[_[Low High]]t i Tier Index.
  assert(T:t=W 0 \/ t=W 1).
  { pose proof(U_range t);assert(U t=0 \/ U t=1)by lia;
      destruct H0;[left|right];apply U_injective;assumption. }
  destruct T as[T|T];subst t.
  - pose proof(str_count _ _ _ Low)as Count;change (U(count(constructorSchema CStr)m(W 0))=0)in Count;rewrite Count in Index;pose proof(U_range i);lia.
  - pose proof(str_count _ _ _ High)as Count;change (U(count(constructorSchema CStr)m(W 1))=0)in Count;rewrite Count in Index;pose proof(U_range i);lia.
Qed.
Theorem initial_name_pool_bounded m : EmptyArenaStorage m -> NamePoolBounded m.
Proof. intro Empty;destruct(empty_arena_levels m Empty)as[Names[Levels[Built Obs]]];apply empty_name_pool_bounded;exact(proj1 Names). Qed.
Theorem string_write_pool_bounded m final : StringWriteFrame m final ->
  U(poolTop m)<=U(poolTop final) -> NamePoolBounded m -> NamePoolBounded final.
Proof.
  intros Frame Top Bound t i Tier Index;rewrite(string_constructor_count CStr m final t Tier Frame)in Index.
  rewrite !(string_constructor_field CStr m final t i _ Frame);specialize(Bound t i Tier Index);lia.
Qed.
Theorem other_constructor_pool_bounded c m final : c<>CStr -> ConstructorFrame c m final ->
  NamePoolBounded m -> NamePoolBounded final.
Proof.
  intros Different Frame Bound t i Tier Index.
  rewrite(protected_constructor_count c CStr m final t Different Tier Frame)in Index.
  unfold poolTop;rewrite(protected_pool_top c m final Frame),
    !(protected_constructor_field c CStr m final t i _ Different Frame);apply Bound;assumption.
Qed.
Print Assumptions initial_name_pool_bounded.
Print Assumptions string_write_pool_bounded.
Print Assumptions other_constructor_pool_bounded.
End AguaLArenaNamePoolBounded.
