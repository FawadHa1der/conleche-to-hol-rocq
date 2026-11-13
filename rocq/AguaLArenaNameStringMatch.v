(** Actual string-name record matching composes the shared equality call
    after checking the stored prefix, fingerprint and component length. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsFunction.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsFunction.
Unset Implicit Arguments.
Module AguaLArenaNameStringMatch.
Definition nameStringMatchValue m t i pre o l h :=
  eqb (field (constructorSchema CStr) m t i (W 0)) pre &&
  eqb (field (constructorSchema CStr) m t i (W 3)) h &&
  eqb (field (constructorSchema CStr) m t i (W 2)) l &&
  poolEq m (field (constructorSchema CStr) m t i (W 1)) o l (W 0).
Local Opaque U W.
Theorem name_string_match_function p eqName fuel s r final : lookup p eqName=Some exactLimbsEq ->
  exec p fuel (body (exactNameStringMatch eqName)) s=Ok (r,final) -> heap final=heap s /\
  r=Returned [if nameStringMatchValue (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3) (locals s 4) (locals s 5)
    then W 1 else W 0].
Proof.
  intro Lookup; destruct fuel as [|fuel]; [discriminate|].
  cbn [exec exactNameStringMatch body step evalC evalCmp evalE evalBin bind setLoc locals heap]; fold mul add.
  unfold ld64,checked.
  cbn [heap locals Nat.eqb].

  destruct (getZ (words (heap s) (tierA 35 (locals s 0))) (U (mul (locals s 1) (W 4)))) as [pre|] eqn:Pre;
    cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
  destruct (eqb pre (locals s 2)) eqn:P; cbn [negb bind setLoc locals heap Nat.eqb].
  - destruct (getZ (words (heap s) (tierA 35 (locals s 0))) (U (add (mul (locals s 1) (W 4)) (W 3)))) as [h|] eqn:Hash;
      cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
    destruct (eqb h (locals s 5)) eqn:H; cbn [negb bind setLoc locals heap Nat.eqb].
    + destruct (getZ (words (heap s) (tierA 35 (locals s 0))) (U (add (mul (locals s 1) (W 4)) (W 2)))) as [l|] eqn:Length;
        cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
      destruct (eqb l (locals s 4)) eqn:L; cbn [negb bind setLoc locals heap Nat.eqb].
      * cbn [evalArgs evalE evalBin bind setLoc locals heap Nat.eqb]; fold add mul; unfold ld64,checked; cbn [heap locals Nat.eqb].
        destruct (getZ (words (heap s) (tierA 35 (locals s 0))) (U (add (mul (locals s 1) (W 4)) (W 1)))) as [o|] eqn:Offset;
          cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
        set (ready:=setLoc s 6 (mul (locals s 1) (W 4))).
        destruct (invoke p (exec p fuel) eqName [o;locals s 3;locals s 4] ready) as [[values mid]|error] eqn:Call;
          cbn [bind setLoc locals heap Nat.eqb]; [|discriminate].
        destruct (limbs_invoke p eqName fuel ready o (locals s 3) (locals s 4) values mid Lookup Call) as [Values State].
        subst values mid; cbn [setLocs setLoc locals hd tl evalArgs evalE bind].
        intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
        unfold nameStringMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
        rewrite add_zero,Pre,Hash,Length,Offset,P,H,L; reflexivity.
      * cbn [evalArgs evalE bind]; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
        unfold nameStringMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
        rewrite add_zero,Pre,Hash,Length,P,H,L; reflexivity.
    + cbn [evalArgs evalE bind]; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
      unfold nameStringMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
      rewrite add_zero,Pre,Hash,P,H; reflexivity.
  - cbn [evalArgs evalE bind]; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    unfold nameStringMatchValue,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
    rewrite add_zero,Pre,P; reflexivity.
Qed.
Theorem name_string_match_invoke p name eqName fuel s t i pre o l h values final :
  lookup p eqName=Some exactLimbsEq -> lookup p name=Some (exactNameStringMatch eqName) ->
  invoke p (exec p fuel) name [t;i;pre;o;l;h] s=Ok (values,final) ->
  values=[if nameStringMatchValue (heap s) t i pre o l h then W 1 else W 0] /\ final=s.
Proof.
  intros Eq Lookup Run; apply invoke_body with (fd:=exactNameStringMatch eqName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (name_string_match_function p eqName fuel (State (heap s) (localsInit [t;i;pre;o;l;h])) r last Eq Body)
    as [Memory Signal].
  subst r; cbn [retVal] in Values; split; [exact Values|].
  subst final; rewrite Memory; destruct s; reflexivity.
Qed.
Print Assumptions name_string_match_function.
Print Assumptions name_string_match_invoke.
End AguaLArenaNameStringMatch.
