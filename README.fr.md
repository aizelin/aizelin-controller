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
  <img alt="aizelin-controller : la commande nominale passe par un filtre de sûreté prouvé sur un modèle entier ; son code bedrock2 est prouvé conforme ; le binaire n'est pas couvert par les théorèmes" src="docs/img/how-it-works.fr.svg" width="640">
</p>

## État
`spec/Controller.v` : modèle entier (plante, distance d'arrêt, filtre) et preuves, sans axiome, sous les hypothèses 0 ≤ D < U et 2·margin ≤ L (piste assez longue pour le repli, voir la conception) :
- `filter_safe`, `run_in_track` : quelle que soit la commande nominale et la perturbation admissible, un pas filtré conserve l'invariant, et un chariot parti du repos sur la piste y reste.
- `filter_minimal` : le filtre n'intervient que si une perturbation admissible ferait sortir de l'invariant.
- `safe_iff_viable` : l'invariant est exactement l'ensemble des états d'où une loi de commande bornée peut tenir la piste.

`spec/TestController.v` : exécutions calculées (`vm_compute`), et sorties de piste pour deux gardes affaiblies.

`src/ControllerCode.v` : le filtre en bedrock2, 241 instructions RV32IM (964 octets). Preuve de conformité : `proofs/CtlStep.v`.

Détails : [docs/conception.md](docs/conception.md).

## Compilation
Sous Linux ou WSL, Rocq 9.2 :
- `bash scripts/build.sh` : modèle et preuves du modèle.
- `bash scripts/build-impl.sh` : bedrock2, avec `DEPS` pointant un bedrock2 construit (commit f3d6551, avec coqutil et riscv-coq).
- `bash tools/test/run.sh` : test croisé sous qemu-user (C émis par bedrock2 et compilé par gcc ; 18 000 pas identiques à une réécriture Python du modèle).

## Limites
Modèle discret, sûreté aux seuls instants d'échantillonnage : pas de dynamique continue, de latence ni de bruit de capteur. Paramètres bornés pour l'arithmétique 32 bits (L ≤ 32767, U ≤ 8191). Les théorèmes portent sur le code bedrock2 ; le théorème de correction du compilateur n'est pas instancié sur ce filtre (le binaire n'est pas couvert). Cette version ne contient aucune exécution sur le processeur Aizelin.

Les preuves ont été recompilées depuis un clone neuf pour cette version ; l'essai sur émulateur n'a pas été rejoué.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
