(** All post-guard instructions in print_verdict, in ELF order. The
    slices are determined by their byte lengths, including skipped arms. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64OutputSteps.
Import ListNotations X64Words X64 X64SetupStoreBytes X64OutputSteps.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputBytes.

Definition compareResource := [B 72; B 131; B 254; B 1].
Definition branchResource := [B 116; B 46].
Definition testStatus := [B 72; B 133; B 246].
Definition branchTagged := [B 117; B 58].
Definition formatOk := [B 72; B 141; B 5; B 164; B 47; B 233; B 255].
Definition valueArg := [B 72; B 137; B 254].
Definition formatArg := [B 72; B 137; B 199].
Definition clearOk := [B 49; B 192].
Definition callOk := [B 232; B 30; B 76; B 17; B 0].
Definition jumpOk := [B 233; B 164; B 0; B 0; B 0].
Definition formatAccept := [B 72; B 141; B 61; B 177; B 70; B 233; B 255].
Definition callAccept := [B 232; B 189; B 76; B 17; B 0].
Definition clearAccept := [B 49; B 192].
Definition restoreAccept := [B 89].
Definition returnAccept := [B 195].
Definition formatResource := [B 72; B 141; B 61; B 80; B 72; B 233; B 255].
Definition callResource := [B 232; B 173; B 76; B 17; B 0].
Definition jumpResource := [B 233; B 131; B 0; B 0; B 0].
Definition copyCode := [B 137; B 248].
Definition maskCode := [B 131; B 224; B 3].
Definition copyReason := [B 72; B 137; B 249].
Definition shiftReason := [B 72; B 193; B 233; B 2].
Definition compareReason := [B 72; B 129; B 255; B 127; B 2; B 0; B 0].
Definition branchUnknown := [B 119; B 16].
Definition reasonTable := [B 72; B 141; B 53; B 208; B 77; B 255; B 255].
Definition signOffset := [B 72; B 99; B 20; B 142].
Definition addTable := [B 72; B 1; B 242].
Definition jumpMessage := [B 235; B 7].
Definition unknownPtr := [B 72; B 141; B 21; B 245; B 61; B 233; B 255].
Definition testReason := [B 72; B 133; B 201].
Definition emptyPtr := [B 72; B 141; B 13; B 144; B 45; B 233; B 255].
Definition separatorPtr := [B 72; B 141; B 53; B 19; B 72; B 233; B 255].
Definition selectSeparator := [B 72; B 15; B 68; B 241].
Definition compareDecline := [B 131; B 248; B 2].
Definition branchDecline := [B 116; B 26].
Definition compareReject := [B 131; B 248; B 1].
Definition branchError := [B 117; B 42].
Definition formatReject := [B 72; B 141; B 61; B 137; B 44; B 233; B 255].
Definition clearReject := [B 49; B 192].
Definition callReject := [B 232; B 159; B 75; B 17; B 0].
Definition statusReject := [B 184; B 1; B 0; B 0; B 0].
Definition restoreReject := [B 89].
Definition returnReject := [B 195].
Definition formatDecline := [B 72; B 141; B 61; B 180; B 68; B 233; B 255].
Definition clearDecline := [B 49; B 192].
Definition callDecline := [B 232; B 138; B 75; B 17; B 0].
Definition statusDecline := [B 184; B 2; B 0; B 0; B 0].
Definition restoreDecline := [B 89].
Definition returnDecline := [B 195].
Definition formatError := [B 72; B 141; B 61; B 29; B 45; B 233; B 255].
Definition clearError := [B 49; B 192].
Definition callError := [B 232; B 117; B 75; B 17; B 0].
Definition statusError := [B 184; B 3; B 0; B 0; B 0].
Definition restoreError := [B 89].
Definition returnError := [B 195].

Definition outputText :=
  compareResource ++ branchResource ++ testStatus ++ branchTagged ++
  formatOk ++ valueArg ++ formatArg ++ clearOk ++
  callOk ++ jumpOk ++ formatAccept ++ callAccept ++
  clearAccept ++ restoreAccept ++ returnAccept ++ formatResource ++
  callResource ++ jumpResource ++ copyCode ++ maskCode ++
  copyReason ++ shiftReason ++ compareReason ++ branchUnknown ++
  reasonTable ++ signOffset ++ addTable ++ jumpMessage ++
  unknownPtr ++ testReason ++ emptyPtr ++ separatorPtr ++
  selectSeparator ++ compareDecline ++ branchDecline ++ compareReject ++
  branchError ++ formatReject ++ clearReject ++ callReject ++
  statusReject ++ restoreReject ++ returnReject ++ formatDecline ++
  clearDecline ++ callDecline ++ statusDecline ++ restoreDecline ++
  returnDecline ++ formatError ++ clearError ++ callError ++
  statusError ++ restoreError ++ returnError.

Definition Loaded m b := BytesAt m (site b 1499827) outputText.

Lemma output_size : Z.of_nat (List.length outputText) = 207.
Proof. reflexivity. Qed.

Lemma at_compareResource m b : Loaded m b -> BytesAt m (site b 1499827) compareResource.
Proof. exact (subbytes m b 1499827 outputText 0 compareResource eq_refl). Qed.

Lemma at_branchResource m b : Loaded m b -> BytesAt m (site b 1499831) branchResource.
Proof. exact (subbytes m b 1499827 outputText 4 branchResource eq_refl). Qed.

Lemma at_testStatus m b : Loaded m b -> BytesAt m (site b 1499833) testStatus.
Proof. exact (subbytes m b 1499827 outputText 6 testStatus eq_refl). Qed.

Lemma at_branchTagged m b : Loaded m b -> BytesAt m (site b 1499836) branchTagged.
Proof. exact (subbytes m b 1499827 outputText 9 branchTagged eq_refl). Qed.

Lemma at_formatOk m b : Loaded m b -> BytesAt m (site b 1499838) formatOk.
Proof. exact (subbytes m b 1499827 outputText 11 formatOk eq_refl). Qed.

Lemma at_valueArg m b : Loaded m b -> BytesAt m (site b 1499845) valueArg.
Proof. exact (subbytes m b 1499827 outputText 18 valueArg eq_refl). Qed.

Lemma at_formatArg m b : Loaded m b -> BytesAt m (site b 1499848) formatArg.
Proof. exact (subbytes m b 1499827 outputText 21 formatArg eq_refl). Qed.

Lemma at_clearOk m b : Loaded m b -> BytesAt m (site b 1499851) clearOk.
Proof. exact (subbytes m b 1499827 outputText 24 clearOk eq_refl). Qed.

Lemma at_callOk m b : Loaded m b -> BytesAt m (site b 1499853) callOk.
Proof. exact (subbytes m b 1499827 outputText 26 callOk eq_refl). Qed.

Lemma at_jumpOk m b : Loaded m b -> BytesAt m (site b 1499858) jumpOk.
Proof. exact (subbytes m b 1499827 outputText 31 jumpOk eq_refl). Qed.

Lemma at_formatAccept m b : Loaded m b -> BytesAt m (site b 1499863) formatAccept.
Proof. exact (subbytes m b 1499827 outputText 36 formatAccept eq_refl). Qed.

Lemma at_callAccept m b : Loaded m b -> BytesAt m (site b 1499870) callAccept.
Proof. exact (subbytes m b 1499827 outputText 43 callAccept eq_refl). Qed.

Lemma at_clearAccept m b : Loaded m b -> BytesAt m (site b 1499875) clearAccept.
Proof. exact (subbytes m b 1499827 outputText 48 clearAccept eq_refl). Qed.

Lemma at_restoreAccept m b : Loaded m b -> BytesAt m (site b 1499877) restoreAccept.
Proof. exact (subbytes m b 1499827 outputText 50 restoreAccept eq_refl). Qed.

Lemma at_returnAccept m b : Loaded m b -> BytesAt m (site b 1499878) returnAccept.
Proof. exact (subbytes m b 1499827 outputText 51 returnAccept eq_refl). Qed.

Lemma at_formatResource m b : Loaded m b -> BytesAt m (site b 1499879) formatResource.
Proof. exact (subbytes m b 1499827 outputText 52 formatResource eq_refl). Qed.

Lemma at_callResource m b : Loaded m b -> BytesAt m (site b 1499886) callResource.
Proof. exact (subbytes m b 1499827 outputText 59 callResource eq_refl). Qed.

Lemma at_jumpResource m b : Loaded m b -> BytesAt m (site b 1499891) jumpResource.
Proof. exact (subbytes m b 1499827 outputText 64 jumpResource eq_refl). Qed.

Lemma at_copyCode m b : Loaded m b -> BytesAt m (site b 1499896) copyCode.
Proof. exact (subbytes m b 1499827 outputText 69 copyCode eq_refl). Qed.

Lemma at_maskCode m b : Loaded m b -> BytesAt m (site b 1499898) maskCode.
Proof. exact (subbytes m b 1499827 outputText 71 maskCode eq_refl). Qed.

Lemma at_copyReason m b : Loaded m b -> BytesAt m (site b 1499901) copyReason.
Proof. exact (subbytes m b 1499827 outputText 74 copyReason eq_refl). Qed.

Lemma at_shiftReason m b : Loaded m b -> BytesAt m (site b 1499904) shiftReason.
Proof. exact (subbytes m b 1499827 outputText 77 shiftReason eq_refl). Qed.

Lemma at_compareReason m b : Loaded m b -> BytesAt m (site b 1499908) compareReason.
Proof. exact (subbytes m b 1499827 outputText 81 compareReason eq_refl). Qed.

Lemma at_branchUnknown m b : Loaded m b -> BytesAt m (site b 1499915) branchUnknown.
Proof. exact (subbytes m b 1499827 outputText 88 branchUnknown eq_refl). Qed.

Lemma at_reasonTable m b : Loaded m b -> BytesAt m (site b 1499917) reasonTable.
Proof. exact (subbytes m b 1499827 outputText 90 reasonTable eq_refl). Qed.

Lemma at_signOffset m b : Loaded m b -> BytesAt m (site b 1499924) signOffset.
Proof. exact (subbytes m b 1499827 outputText 97 signOffset eq_refl). Qed.

Lemma at_addTable m b : Loaded m b -> BytesAt m (site b 1499928) addTable.
Proof. exact (subbytes m b 1499827 outputText 101 addTable eq_refl). Qed.

Lemma at_jumpMessage m b : Loaded m b -> BytesAt m (site b 1499931) jumpMessage.
Proof. exact (subbytes m b 1499827 outputText 104 jumpMessage eq_refl). Qed.

Lemma at_unknownPtr m b : Loaded m b -> BytesAt m (site b 1499933) unknownPtr.
Proof. exact (subbytes m b 1499827 outputText 106 unknownPtr eq_refl). Qed.

Lemma at_testReason m b : Loaded m b -> BytesAt m (site b 1499940) testReason.
Proof. exact (subbytes m b 1499827 outputText 113 testReason eq_refl). Qed.

Lemma at_emptyPtr m b : Loaded m b -> BytesAt m (site b 1499943) emptyPtr.
Proof. exact (subbytes m b 1499827 outputText 116 emptyPtr eq_refl). Qed.

Lemma at_separatorPtr m b : Loaded m b -> BytesAt m (site b 1499950) separatorPtr.
Proof. exact (subbytes m b 1499827 outputText 123 separatorPtr eq_refl). Qed.

Lemma at_selectSeparator m b : Loaded m b -> BytesAt m (site b 1499957) selectSeparator.
Proof. exact (subbytes m b 1499827 outputText 130 selectSeparator eq_refl). Qed.

Lemma at_compareDecline m b : Loaded m b -> BytesAt m (site b 1499961) compareDecline.
Proof. exact (subbytes m b 1499827 outputText 134 compareDecline eq_refl). Qed.

Lemma at_branchDecline m b : Loaded m b -> BytesAt m (site b 1499964) branchDecline.
Proof. exact (subbytes m b 1499827 outputText 137 branchDecline eq_refl). Qed.

Lemma at_compareReject m b : Loaded m b -> BytesAt m (site b 1499966) compareReject.
Proof. exact (subbytes m b 1499827 outputText 139 compareReject eq_refl). Qed.

Lemma at_branchError m b : Loaded m b -> BytesAt m (site b 1499969) branchError.
Proof. exact (subbytes m b 1499827 outputText 142 branchError eq_refl). Qed.

Lemma at_formatReject m b : Loaded m b -> BytesAt m (site b 1499971) formatReject.
Proof. exact (subbytes m b 1499827 outputText 144 formatReject eq_refl). Qed.

Lemma at_clearReject m b : Loaded m b -> BytesAt m (site b 1499978) clearReject.
Proof. exact (subbytes m b 1499827 outputText 151 clearReject eq_refl). Qed.

Lemma at_callReject m b : Loaded m b -> BytesAt m (site b 1499980) callReject.
Proof. exact (subbytes m b 1499827 outputText 153 callReject eq_refl). Qed.

Lemma at_statusReject m b : Loaded m b -> BytesAt m (site b 1499985) statusReject.
Proof. exact (subbytes m b 1499827 outputText 158 statusReject eq_refl). Qed.

Lemma at_restoreReject m b : Loaded m b -> BytesAt m (site b 1499990) restoreReject.
Proof. exact (subbytes m b 1499827 outputText 163 restoreReject eq_refl). Qed.

Lemma at_returnReject m b : Loaded m b -> BytesAt m (site b 1499991) returnReject.
Proof. exact (subbytes m b 1499827 outputText 164 returnReject eq_refl). Qed.

Lemma at_formatDecline m b : Loaded m b -> BytesAt m (site b 1499992) formatDecline.
Proof. exact (subbytes m b 1499827 outputText 165 formatDecline eq_refl). Qed.

Lemma at_clearDecline m b : Loaded m b -> BytesAt m (site b 1499999) clearDecline.
Proof. exact (subbytes m b 1499827 outputText 172 clearDecline eq_refl). Qed.

Lemma at_callDecline m b : Loaded m b -> BytesAt m (site b 1500001) callDecline.
Proof. exact (subbytes m b 1499827 outputText 174 callDecline eq_refl). Qed.

Lemma at_statusDecline m b : Loaded m b -> BytesAt m (site b 1500006) statusDecline.
Proof. exact (subbytes m b 1499827 outputText 179 statusDecline eq_refl). Qed.

Lemma at_restoreDecline m b : Loaded m b -> BytesAt m (site b 1500011) restoreDecline.
Proof. exact (subbytes m b 1499827 outputText 184 restoreDecline eq_refl). Qed.

Lemma at_returnDecline m b : Loaded m b -> BytesAt m (site b 1500012) returnDecline.
Proof. exact (subbytes m b 1499827 outputText 185 returnDecline eq_refl). Qed.

Lemma at_formatError m b : Loaded m b -> BytesAt m (site b 1500013) formatError.
Proof. exact (subbytes m b 1499827 outputText 186 formatError eq_refl). Qed.

Lemma at_clearError m b : Loaded m b -> BytesAt m (site b 1500020) clearError.
Proof. exact (subbytes m b 1499827 outputText 193 clearError eq_refl). Qed.

Lemma at_callError m b : Loaded m b -> BytesAt m (site b 1500022) callError.
Proof. exact (subbytes m b 1499827 outputText 195 callError eq_refl). Qed.

Lemma at_statusError m b : Loaded m b -> BytesAt m (site b 1500027) statusError.
Proof. exact (subbytes m b 1499827 outputText 200 statusError eq_refl). Qed.

Lemma at_restoreError m b : Loaded m b -> BytesAt m (site b 1500032) restoreError.
Proof. exact (subbytes m b 1499827 outputText 205 restoreError eq_refl). Qed.

Lemma at_returnError m b : Loaded m b -> BytesAt m (site b 1500033) returnError.
Proof. exact (subbytes m b 1499827 outputText 206 returnError eq_refl). Qed.

End X64OutputBytes.
Print Assumptions X64OutputBytes.output_size X64OutputBytes.at_returnError.
