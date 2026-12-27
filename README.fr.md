> **Ce projet a déménagé** dans [aizelin-modules/controller](https://github.com/aizelin/aizelin-modules/tree/main/controller). Ce dépôt est archivé.

<div align="center">

# aizelin-controller

**Français** · [English](README.md)

**Un filtre de sûreté pour un chariot sur une piste, prouvé en Rocq.**<br/>
Quelles que soient la commande et la perturbation admise, le chariot reste sur la piste (dans le modèle).

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[Comment ça marche](#comment-ça-marche) · [État](#état) · [Compilation](#compilation) · [Limites](#limites)

</div>

---

## Comment ça marche

<p align="center">
  <img alt="aizelin-controller : la commande nominale passe par un filtre de sûreté prouvé sur un modèle entier ; son code bedrock2 et le binaire RV32IM compilé, boucle de commande comprise, sont prouvés conformes sur la sémantique riscv-coq ; le matériel n'est pas couvert par les théorèmes" src="docs/img/how-it-works.fr.svg" width="640">
</p>

## État
`spec/Controller.v` : modèle entier (plante, distance d'arrêt, filtre) et preuves, sans axiome, sous les conditions ci-dessous :
- `filter_safe`, `run_in_track` : quelles que soient la commande nominale et les perturbations admissibles, l'invariant est conservé (`filter_safe`) et le chariot, parti au repos sur la piste, y reste à chaque pas (`run_in_track`).
- `filter_minimal` : le filtre ne remplace la commande saturée que si une perturbation admissible ferait sortir de l'invariant.
- `safe_iff_viable` : l'invariant est exactement l'ensemble des états d'où une loi de commande bornée, qui ne voit pas la perturbation à venir, peut tenir la piste.

Conditions : |u| ≤ U, |d| ≤ D, 0 ≤ D < U et une piste assez longue pour le repli, 2·margin ≤ L (margin = 2D + distance d'arrêt depuis la vitesse 2D).

`spec/TestController.v` : exécutions calculées (`vm_compute`), et sorties de piste pour deux gardes affaiblies.

`spec/NoisyController.v` : capteur imparfait, sur la spécification seulement (ni le code, ni le binaire, qui réalisent le filtre pour capteur exact), sans axiome :
- `nrun_in_track` : si l'erreur de mesure est bornée (e sur la position, f sur la vitesse) et si 2·M + 2e ≤ L, avec M = 2(D+f) + distance d'arrêt depuis la vitesse 2(D+f), un filtre renforcé garde le chariot sur la piste à chaque pas depuis tout état de l'invariant, pour toute commande nominale et toute perturbation admissible.
- `safe_iff_nviable` : sous la même condition, l'invariant est le même qu'avec un capteur exact ; le bruit coûte des refus de commande et une piste plus longue.
- `drun_in_track` : même garantie quand la mesure, bruitée, arrive avec un pas de retard ; la condition est celle ci-dessus avec les erreurs e+f+D et f+D, et l'estimation initiale respecte ces bornes.

`spec/TestNoisyController.v` : avec une erreur d'une unité, ou un pas de retard, le filtre pour capteur exact sort de la piste ; le filtre renforcé y reste.

`src/ControllerCode.v` : le filtre en bedrock2, 241 instructions RV32IM (964 octets). Preuve de conformité, depuis un état de l'invariant : `proofs/CtlStep.v`.

`proofs/ControllerE2E.v`, théorème `ctl_step_binary` : sur le binaire compilé par le compilateur prouvé de bedrock2, exécuté par la sémantique riscv-coq, un appel de `ctl_step` depuis un état de l'invariant revient à l'appelant, écrit la commande `filter` du modèle, et l'état suivant reste dans l'invariant et sur la piste pour toute perturbation admissible. Axiomes : extensionnalité propositionnelle et fonctionnelle. Hypothèses (chargement, pile, séparation mémoire, ABI) : [docs/conception.md](docs/conception.md#théorème-sur-le-binaire).

`proofs/ControllerWitness.v` : un état initial concret vérifie toutes les hypothèses ; exécution calculée du binaire depuis cet état : 283 pas et commande −100 quand la garde intervient, 244 pas et commande nominale 37 sinon.

`src/ControllerBoot.v` et `proofs/ControllerLoop.v` : amorce de 11 instructions et boucle de commande depuis le reset, en boucle fermée avec le chariot, qui part de l'invariant. À toute étape atteinte il reste sur la piste (`loop_safe`), le programme finit toujours par publier une commande (`loop_progress`) et, pour toute suite de perturbations admissibles et de commandes nominales, il existe une exécution depuis le reset qui mène à l'état que donne le modèle (`loop_follows_model`). Environnement et invariant : [docs/conception.md](docs/conception.md#boucle-et-démarrage).

`proofs/ControllerLoopWitness.v` : un état au reset concret vérifie toutes les hypothèses, et une amorce qui n'appelle pas le filtre fait sortir le chariot de la piste.

Le binaire de ces 241 instructions (`binary_ctl`) a été exécuté par le processeur Aizelin en simulation RTL, sans écart avec le modèle sur 56 355 appels : [tools/rtl](tools/rtl/README.fr.md). Les théorèmes ci-dessus portent sur la sémantique riscv-coq, pas sur ce RTL.

Détails : [docs/conception.md](docs/conception.md).

## Compilation
Sous Linux ou WSL, Rocq 9.2 :
- `bash scripts/build.sh` : modèle et preuves du modèle.
- `bash scripts/build-impl.sh` : code bedrock2, preuves et théorèmes sur le binaire et sur la boucle, avec `DEPS` pointant un bedrock2 construit, compilateur compris (commit f3d6551, avec coqutil et riscv-coq).
- `bash tools/test/run.sh` : test croisé sous qemu-user (C engendré par bedrock2 et compilé par gcc ; 18 000 pas identiques à une réécriture du modèle en Python).
- `bash tools/rtl/run.sh` : exécution sur le RTL du processeur, comparée au modèle Rocq ; demande Verilator et le dépôt du processeur, voir [tools/rtl](tools/rtl/README.fr.md).

## Limites
Modèle discret : la sûreté porte sur les instants d'échantillonnage ; pas de dynamique continue. Le bruit de capteur borné et le retard d'un pas ne sont traités que dans la spécification (`spec/NoisyController.v`) : le code bedrock2, le binaire et la boucle supposent une mesure exacte et sans retard ; leur garantie ne vaut pas sinon. Paramètres bornés pour l'arithmétique 32 bits (L ≤ 32767, U ≤ 8191). En boucle fermée, le chariot avance d'un pas par commande publiée, après un délai quelconque : aucune garantie temporelle (ni période ni échéance). L'environnement est une hypothèse : il n'agit que lorsque `strobe` = 1, n'écrit que le capteur et `strobe`, donne l'état exact et une perturbation |d| ≤ D. La machine est celle de riscv-coq, sans interruptions ni périphériques, et non le matériel : aucun théorème ne relie ces résultats au RTL. L'appel de `ctl_step` est testé en simulation RTL, sans l'amorce de boucle ; aucun essai sur carte. La sortie C compilée par gcc n'est couverte que par le test croisé. Les scripts contrôlent les axiomes par les `Print Assumptions` présents dans les fichiers ; `safe_rest`, `backup_safe` et `filter_safe` n'en ont pas en propre et sont couverts par celui de `run_in_track`, qui les utilise.

Les preuves ont été recompilées depuis un clone neuf pour cette version et l'essai sur émulateur a été rejoué. La simulation RTL et ses contre-épreuves n'ont pas été rejouées : leurs résultats sont ceux consignés dans [tools/rtl](tools/rtl/README.fr.md), pour le même code source du filtre.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
