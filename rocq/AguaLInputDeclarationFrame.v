(** Actual allocated rows retain all physical payload meanings when only
    the source byte array is replaced. Parameter readiness is retained too. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLInputView AguaLInputPhysicalReadback
 AguaLFrontNameMeaning AguaLFrontDeclRowMeaning AguaLFrontInductiveReadbackFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontFullDeclarationFrame AguaLFrontFullDeclarationArena.
Import X64Words AguaL AguaLArenaMemory AguaLInputView AguaLInputPhysicalReadback
 AguaLFrontNameMeaning AguaLFrontDeclRowMeaning AguaLFrontInductiveReadbackFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontFullDeclarationFrame AguaLFrontFullDeclarationArena.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInputDeclarationFrame.
Local Opaque U W add.
Lemma input_inductive_readback input data levels m:
 InductiveReadbackFrame levels levels m(inputMemory input data m)/\
 InductiveReadbackFrame levels levels(inputMemory input data m)m.
Proof.
 split;constructor.
 - intros h name[fuel Read];exists fuel;rewrite input_syntax_name;exact Read.
 - intros h value[nf[lf[ef Read]]];exists nf,lf,ef;rewrite input_full_expr;exact Read.
 - intros h name[fuel Read];exists fuel;rewrite input_syntax_name in Read;exact Read.
 - intros h value[nf[lf[ef Read]]];exists nf,lf,ef;rewrite input_full_expr in Read;exact Read.
Qed.
Theorem input_full_declaration_arena input data levels m declarations:
 ParamReady m->
 (FullDeclarationArena levels(inputMemory input data m)declarations<->FullDeclarationArena levels m declarations).
Proof.
 intro Ready;split;intros[Count Rows];split;try exact Count;intros index declaration At.
 - eapply full_declaration_row_prefix;[exact(proj2(input_inductive_readback input data levels m))|exact Ready|exact Ready| | | |exact(Rows index declaration At)].
   + unfold ParamPrefix;intros;reflexivity.
   + apply Z.le_refl.
   + intros;reflexivity.
 - eapply full_declaration_row_prefix;[exact(proj1(input_inductive_readback input data levels m))|exact Ready|exact Ready| | | |exact(Rows index declaration At)].
   + unfold ParamPrefix;intros;reflexivity.
   + apply Z.le_refl.
   + intros;reflexivity.
Qed.
End AguaLInputDeclarationFrame.
Print Assumptions AguaLInputDeclarationFrame.input_full_declaration_arena.
