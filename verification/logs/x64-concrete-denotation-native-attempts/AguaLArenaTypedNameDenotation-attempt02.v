(** Direct finite-fuel NStore denotation, following pinned
    ConRon/Arena/Denote.lean:80-92. Numeric components remain unbounded Nat
    in this evaluator. The only conversion to a machine word occurs in the
    separate graph projection, whose equality theorem requires explicit
    representability of numeric node payloads.

    Name strings use the existing Syntax.Name UTF-8 byte representation,
    unlike the scalar-list representation of Syntax.Literal.LitStr. We name
    a sufficient encoding boundary below; we do not assert that arbitrary
    stored lists satisfy it or prove full Lean String correspondence here.

    These are option-valued equations at precisely the supplied fuel. They
    do not assume that every live handle denotes, establish rank/NStoreWF,
    or reduce a successful caller-supplied fuel to nodeCount+1. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax Scan ScanUtf8Encode ScanUtf8Roundtrip
 X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaNameGraph AguaLArenaNameDenotation
 AguaLArenaNameSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax.
Import X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaNameGraph AguaLArenaNameDenotation
 AguaLArenaNameSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax.
Unset Implicit Arguments.
Module AguaLArenaTypedNameDenotation.

Definition SourceNameBytes (bytes:list nat) : Prop :=
 exists scalars,Forall ScanUtf8Roundtrip.Scalar scalars /\
  bytes=ScanUtf8Encode.encodeList scalars.

Theorem source_name_bytes_encoded scalars : Forall ScanUtf8Roundtrip.Scalar scalars ->
 SourceNameBytes(ScanUtf8Encode.encodeList scalars).
Proof. intro Valid;exists scalars;split;[exact Valid|reflexivity]. Qed.

Theorem source_name_bytes_decode bytes : SourceNameBytes bytes ->
 exists scalars,Forall ScanUtf8Roundtrip.Scalar scalars /\ Scan.decodeUTF8 bytes=Some scalars.
Proof.
 intros[scalars[Valid Encoded]];exists scalars;split;[exact Valid|].
 rewrite Encoded;apply ScanUtf8Roundtrip.list_roundtrip;exact Valid.
Qed.

Fixpoint nDenoteAux (st:NStore) (fuel:nat) (h:handle NameKind) : option Syntax.Name :=
 match fuel with
 | O=>None
 | Datatypes.S rest=>match nStoreView st h with
   | None=>None
   | Some NAnonymous=>Some Syntax.NAnon
   | Some(NString p s)=>option_map(fun q=>Syntax.NStr q s)(nDenoteAux st rest p)
   | Some(NNumber p n)=>option_map(fun q=>Syntax.NNum q n)(nDenoteAux st rest p)
   end
 end.

Definition nDenote (st:NStore) (h:handle NameKind) : option Syntax.Name :=
 nDenoteAux st (Datatypes.S(nNodeCount st)) h.

(** No numeric bound is required for this exact source equation. *)
Theorem n_denote_aux_number st fuel h parent number :
 nStoreView st h=Some(NNumber parent number)->
 nDenoteAux st(Datatypes.S fuel)h=
 option_map(fun q=>Syntax.NNum q number)(nDenoteAux st fuel parent).
Proof. intro View;cbn[nDenoteAux];rewrite View;reflexivity. Qed.

Lemma syntax_name_step graph fuel w :
 denoteSyntaxName graph(Datatypes.S fuel)w=
 match nameView graph w with
 | None=>None
 | Some NodeAnon=>Some Syntax.NAnon
 | Some(NodeStr p s)=>option_map(fun q=>Syntax.NStr q s)(denoteSyntaxName graph fuel p)
 | Some(NodeNum p n)=>option_map(fun q=>Syntax.NNum q (Z.to_nat(U n)))(denoteSyntaxName graph fuel p)
 end.
Proof.
 unfold denoteSyntaxName;cbn[denoteName].
 destruct(nameView graph w)as[v|];[destruct v as[|p s|p n]|];try reflexivity;
 destruct(denoteName graph fuel p);reflexivity.
Qed.

Theorem n_denote_aux_projection st fuel h : NStoreNumbersFit st ->
 denoteSyntaxName(nStoreGraph st)fuel(encode h)=nDenoteAux st fuel h.
Proof.
 intro Fits;revert h;induction fuel as[|fuel IH];intro h;[reflexivity|].
 rewrite syntax_name_step;cbn[nDenoteAux];rewrite n_store_encoded_view.
 destruct(nStoreView st h)as[v|]eqn:View;[destruct v as[|p s|p n]|];
   cbn[option_map nNodeWords];try reflexivity.
 - rewrite IH;reflexivity.
 - rewrite IH,(name_number_word_roundtrip n(n_store_number_fits st h p n Fits View)).
   reflexivity.
Qed.

Theorem n_denote_aux_projection_word st fuel w : NStoreNumbersFit st ->
 (U w<hmodulus)%Z ->
 denoteSyntaxName(nStoreGraph st)fuel w=nDenoteAux st fuel(@decode NameKind w).
Proof.
 intros Fits Fit;rewrite <- (encode_decode NameKind w Fit) at 1.
 apply n_denote_aux_projection;exact Fits.
Qed.

Theorem n_denote_projection st h : NStoreNumbersFit st ->
 denoteSyntaxName(nStoreGraph st)(Datatypes.S(nNodeCount st))(encode h)=nDenote st h.
Proof. unfold nDenote;apply n_denote_aux_projection. Qed.

Theorem n_denote_projection_graph_count st h : NStoreNumbersFit st ->
 denoteSyntaxName(nStoreGraph st)(Datatypes.S(nameGraphNodeCount(nStoreGraph st)))(encode h)=nDenote st h.
Proof. rewrite n_store_graph_count;apply n_denote_projection. Qed.

Theorem n_denote_aux_memory st m fuel h :
 NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 denoteMemorySyntaxName m fuel(encode h)=nDenoteAux st fuel h.
Proof.
 intros Fits Stores;rewrite(name_memory_syntax_readback(nStoreGraph st)m fuel(encode h)Stores).
 apply n_denote_aux_projection;exact Fits.
Qed.

Theorem n_denote_memory st m h :
 NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 denoteMemorySyntaxName m(Datatypes.S(nNodeCount st))(encode h)=nDenote st h.
Proof. unfold nDenote;apply n_denote_aux_memory. Qed.

Theorem n_denote_aux_memory_word st m fuel w :
 NStoreNumbersFit st -> NameStores(nStoreGraph st)m -> (U w<hmodulus)%Z ->
 denoteMemorySyntaxName m fuel w=nDenoteAux st fuel(@decode NameKind w).
Proof.
 intros Fits Stores Fit;rewrite <- (encode_decode NameKind w Fit) at 1.
 apply n_denote_aux_memory;assumption.
Qed.

End AguaLArenaTypedNameDenotation.
Print Assumptions AguaLArenaTypedNameDenotation.n_denote_aux_projection.
Print Assumptions AguaLArenaTypedNameDenotation.n_denote_memory.
Print Assumptions AguaLArenaTypedNameDenotation.source_name_bytes_decode.
