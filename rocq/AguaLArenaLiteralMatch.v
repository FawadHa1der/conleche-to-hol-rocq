(** Actual literal record matching composes the shared equality call
    after checking the stored discriminator, fingerprint and component length. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsFunction AguaLArenaLiteralReadCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsFunction AguaLArenaLiteralReadCode.
Unset Implicit Arguments.
Module AguaLArenaLiteralMatch.
Definition literalMatchValue kind m t i o l h :=
  eqb (field (constructorSchema CLit) m t i (W 0)) kind &&
  eqb (field (constructorSchema CLit) m t i (W 3)) h &&
  eqb (field (constructorSchema CLit) m t i (W 2)) l &&
  poolEq m (field (constructorSchema CLit) m t i (W 1)) o l (W 0).
Local Opaque U W.
Theorem literal_match_function kind p eqName fuel s r final : lookup p eqName=Some exactLimbsEq ->
  exec p fuel (body (exactLiteralMatch kind eqName)) s=Ok (r,final) -> heap final=heap s /\
  r=Returned [if literalMatchValue kind (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3) (locals s 4)
    then W 1 else W 0].
Proof.
  intro Lookup; destruct fuel as [|fuel]; [discriminate|].
  cbn [exec exactLiteralMatch body step evalC evalCmp evalE evalBin bind setLoc locals heap]; fold mul add.
  unfold ld64,checked.
  cbn [heap locals Nat.eqb].

  destruct (getZ (words (heap s) (tierA 2 (locals s 0))) (U (mul (locals s 1) (W 4)))) as [pre|] eqn:Pre;
    cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
  destruct (eqb pre kind) eqn:P; cbn [negb bind setLoc locals heap Nat.eqb].
  - destruct (getZ (words (heap s) (tierA 2 (locals s 0))) (U (add (mul (locals s 1) (W 4)) (W 3)))) as [h|] eqn:Hash;
      cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
    destruct (eqb h (locals s 4)) eqn:H; cbn [negb bind setLoc locals heap Nat.eqb].
    + destruct (getZ (words (heap s) (tierA 2 (locals s 0))) (U (add (mul (locals s 1) (W 4)) (W 2)))) as [l|] eqn:Length;
        cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
      destruct (eqb l (locals s 3)) eqn:L; cbn [negb bind setLoc locals heap Nat.eqb].
      * cbn [evalArgs evalE evalBin bind setLoc locals heap Nat.eqb]; fold add mul; unfold ld64,checked; cbn [heap locals Nat.eqb].
        destruct (getZ (words (heap s) (tierA 2 (locals s 0))) (U (add (mul (locals s 1) (W 4)) (W 1)))) as [o|] eqn:Offset;
          cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
        set (ready:=setLoc s 5 (mul (locals s 1) (W 4))).
        destruct (invoke p (exec p fuel) eqName [o;locals s 2;locals s 3] ready) as [[values mid]|error] eqn:Call;
          cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
        destruct (limbs_invoke p eqName fuel ready o (locals s 2) (locals s 3) values mid Lookup Call) as [Values State].
        subst values mid; cbn [setLocs setLoc locals hd tl evalArgs evalE bind].
        intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
        unfold literalMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
        rewrite add_zero,Pre,Hash,Length,Offset,P,H,L; reflexivity.
      * cbn [evalArgs evalE bind]; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
        unfold literalMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
        rewrite add_zero,Pre,Hash,Length,P,H,L; reflexivity.
    + cbn [evalArgs evalE bind]; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
      unfold literalMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
      rewrite add_zero,Pre,Hash,P,H; reflexivity.
  - cbn [evalArgs evalE bind]; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    unfold literalMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
    rewrite add_zero,Pre,P; reflexivity.
Qed.
Theorem literal_match_invoke kind p name eqName fuel s t i o l h values final :
  lookup p eqName=Some exactLimbsEq -> lookup p name=Some (exactLiteralMatch kind eqName) ->
  invoke p (exec p fuel) name [t;i;o;l;h] s=Ok (values,final) ->
  values=[if literalMatchValue kind (heap s) t i o l h then W 1 else W 0] /\ final=s.
Proof.
  intros Eq Lookup Run; apply invoke_body with (fd:=exactLiteralMatch kind eqName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (literal_match_function kind p eqName fuel (State (heap s) (localsInit [t;i;o;l;h])) r last Eq Body)
    as [Memory Signal].
  subst r; cbn [retVal] in Values; split; [exact Values|].
  subst final; rewrite Memory; destruct s; reflexivity.
Qed.
Print Assumptions literal_match_function.
Print Assumptions literal_match_invoke.
End AguaLArenaLiteralMatch.
