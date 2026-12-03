(** The typed level-list keys used by upstream LsNodeView and lsWords.
    Encoding is injective without assumptions. Decoding physical words is
    reversible only after their 32-bit bound has been established; successful
    semantic list readback supplies that bound for every element. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListRecord AguaLArenaUniverseListSyntax AguaLArenaLevelDenotation
 AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationBounds AguaLArenaLevelSyntax.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListRecord AguaLArenaUniverseListSyntax AguaLArenaLevelDenotation
 AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationBounds AguaLArenaLevelSyntax.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListKeys.

Definition LsNodeView := list(handle LevelKind).
Definition lsWords (us:LsNodeView):list word := map (@encode LevelKind) us.
Definition lsHandles (us:list word):LsNodeView := map (@decode LevelKind) us.
Definition ListWordsFit (us:list word) := Forall(fun h=>U h<hmodulus)us.
Definition levelListEq (us vs:LsNodeView) := universeListEq(lsWords us)(lsWords vs).

Theorem handles_words us:lsHandles(lsWords us)=us.
Proof.
 induction us as[|u us IH];[reflexivity|].
 change(decode(encode u)::lsHandles(lsWords us)=u::us).
 rewrite decode_encode,IH;reflexivity.
Qed.

Theorem words_handles us:ListWordsFit us->lsWords(lsHandles us)=us.
Proof.
 intro Fit;induction Fit as[|u us Bound Fits IH];[reflexivity|].
 change(encode(@decode LevelKind u)::lsWords(lsHandles us)=u::us).
 rewrite encode_decode by exact Bound;rewrite IH;reflexivity.
Qed.

Theorem ls_words_injective us vs:lsWords us=lsWords vs->us=vs.
Proof. intro Same;apply(f_equal lsHandles)in Same;rewrite !handles_words in Same;exact Same. Qed.

Theorem fitted_handles_injective us vs:ListWordsFit us->ListWordsFit vs->lsHandles us=lsHandles vs->us=vs.
Proof.
 intros U V Same;apply(f_equal lsWords)in Same;rewrite !words_handles in Same by assumption;exact Same.
Qed.

Theorem level_list_eq_law:EqbLaw levelListEq.
Proof.
 intros us vs;unfold levelListEq;split.
 - intro Same;apply ls_words_injective;exact(proj1(universe_list_eq_law _ _)Same).
 - intro Same;subst;apply(proj2(universe_list_eq_law _ _));reflexivity.
Qed.

Theorem encoded_words_fit us:ListWordsFit(lsWords us).
Proof.
 induction us as[|u us IH];[constructor|].
 cbn[lsWords map];constructor;[|exact IH].
 unfold encode;rewrite U_W,Z.mod_small;pose proof(value_range LevelKind u);
 unfold hmodulus,wordModulus in *;lia.
Qed.

Lemma syntax_read_fit names graph fuel h value:
 denoteSyntaxLevel names graph fuel h=Some value->U h<hmodulus.
Proof.
 unfold denoteSyntaxLevel;destruct(denoteLevel Syntax.Name names graph fuel h)as[tree|]eqn:Read;[|discriminate].
 intro Result;exact(level_denotes_bound Syntax.Name names graph h tree(denote_level_sound _ _ _ _ _ _ Read)).
Qed.

Theorem read_handles_fit names graph fuel words values:
 readUniverseHandles(denoteSyntaxLevel names graph fuel)words=Some values->ListWordsFit words.
Proof.
 intro Read;apply read_universe_handles_spec in Read.
 induction Read as[|h value words values Head Tail IH];constructor.
 - exact(syntax_read_fit names graph fuel _ _ Head).
 - exact IH.
Qed.

Theorem read_handles_encoded names graph fuel words values:
 readUniverseHandles(denoteSyntaxLevel names graph fuel)words=Some values->
 words=lsWords(lsHandles words).
Proof. intro Read;symmetry;apply words_handles;exact(read_handles_fit _ _ _ _ _ Read). Qed.
End AguaLArenaUniverseListKeys.
Print Assumptions AguaLArenaUniverseListKeys.ls_words_injective.
Print Assumptions AguaLArenaUniverseListKeys.fitted_handles_injective.
Print Assumptions AguaLArenaUniverseListKeys.level_list_eq_law.
Print Assumptions AguaLArenaUniverseListKeys.encoded_words_fit.
Print Assumptions AguaLArenaUniverseListKeys.read_handles_encoded.
