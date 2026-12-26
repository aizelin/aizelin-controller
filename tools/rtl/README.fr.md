# Filtre exécuté sur le processeur (simulation RTL)

**Français** · [English](README.md)

Le binaire RV32IM que le compilateur de bedrock2 produit à partir de [src/ControllerCode.v](../../src/ControllerCode.v) (241 instructions) est chargé dans le système complet d'Aizelin (processeur Kami et mémoire, Verilog) et simulé par Verilator. Chaque sortie est comparée à `filter` de [spec/Controller.v](../../spec/Controller.v), évalué par Rocq (`vm_compute`) sur les mêmes entrées ; Rocq vérifie aussi que chaque cas satisfait les hypothèses des théorèmes (paramètres admis, état dans l'invariant).

## Lancer
`bash tools/rtl/run.sh`, puis `bash tools/rtl/mutate.sh` (contre-épreuves). Outils : Rocq 9.2, `riscv64-unknown-elf-gcc`, Verilator, python3, rsync. Variables :
- `DEPS` : bedrock2 construit ;
- `RV` : dépôt du processeur Aizelin ;
- `SYS` : `system.v` de bedrock2 (processor/integration) ;
- `GEN` : Verilog régénéré avec `IADDR=12` (`scripts/regen-verilog.sh` du dépôt du processeur) ;
- `BSC_HOME`, `W` (dossier de travail), `JOBS`, `NRANDOM`, `SEED`.

## Résultats
Graine 1, RAM de 64 Kio, mémoire d'instructions de 16 Kio :

| | |
|---|---|
| Appels comparés | 56 355 : 11 955 aux bords, 30 000 aléatoires, 14 400 en boucle fermée |
| Jeux (L, U, D) | 306 |
| Écarts | 0 |
| Commande nominale appliquée / saturée / repli | 13 666 / 12 424 / 30 265 |
| Cycles par appel de `ctl_step` | min 811, médiane 940, max 964 |

- Bords : états aux limites de l'invariant, vitesses extrêmes, milieu de piste, commandes de part et d'autre des seuils de la garde, `INT_MIN` et `INT_MAX`.
- Boucle fermée : la piste est simulée par le harnais sur le processeur, avec la commande calculée ; la trajectoire entière est comparée et reste sur la piste.
- Cycles : mesurés entre deux écritures mémoire encadrant l'appel, coût d'un appel vide (316 cycles) déduit. Avant chaque appel, les registres que les arguments n'occupent pas reçoivent une valeur non nulle : un binaire qui lit un registre sans l'avoir écrit change la sortie.

## Contre-épreuves
Défauts dans `src/ControllerCode.v`, recompilés par le compilateur de bedrock2 et rejoués sur les 56 355 cas (`mutate.sh sources`) :

| Défaut | Cas différents |
|---|---|
| aucun (témoin) | 0 |
| distance d'arrêt omise au bord droit | 13 906 |
| perturbation ignorée | 11 357 |
| garde du bord gauche décalée de 1 | 3 710 |
| `n * n` au lieu de `n * (n + 1)` | 10 821 |
| saturation à `U - 1` | 20 580 |
| milieu de piste décalé de 1 | 3 975 |

Les six défauts sont détectés, tous les lots se terminent.

Binaires modifiés (`mutate.sh image`) : chacune des 241 instructions remplacée par `nop`, puis 200 bits inversés au hasard, soit 441 mutants. Deux contrôles :
- la simulation compare les sorties ;
- [empreinte.py](empreinte.py) exécute le binaire symboliquement, sur tous les chemins (352 pour l'original) et pour tous les registres de l'appelant. Il refuse un binaire qui écrit hors de ses 200 octets de pile et du mot de sortie, lit hors de là et des entrées, ne rend pas x1 à x31, fait dépendre la sortie d'autre chose que des entrées, sort de son code, ou contient un encodage réservé ou un accès non aligné. `run.sh` l'applique au binaire d'origine, qui est accepté.

| | `nop` | bits | total |
|---|---|---|---|
| détectés par la simulation | 142 | 141 | 283 |
| sans écart en simulation, refusés par `empreinte.py` | 36 | 42 | 78 |
| équivalents : acceptés, mêmes sorties que l'original sur tous les chemins | 63 | 17 | 80 |
| non détectés | 0 | 0 | 0 |

- Les 283 viennent d'une campagne où les registres libres valaient zéro avant l'appel. Avec les registres non nuls du harnais actuel, les 9 défauts graves ont été rejoués (lot 000) et 6 donnent aussi un écart en simulation ; ni les 69 autres refusés ni la campagne entière n'ont été rejoués ainsi.
- Les 78 : 9 défauts graves (4 sorties dépendant d'un registre de l'appelant, 2 lectures à une adresse prise dans un registre de l'appelant, 3 écritures hors de l'empreinte), 55 registres non rendus, 14 autres (7 lectures hors de l'empreinte, 3 accès non alignés, 3 encodages réservés, 1 saut hors du code). Sous `qemu-riscv32`, 8 de ces 14 n'ont aucun effet (5 lectures, 3 accès non alignés) et 6 arrêtent le programme.
- Les 80 équivalents donnent aussi les mêmes sorties, registres et mémoire sous `qemu-riscv32`, sur 20 000 entrées aléatoires chacun.
- Un binaire : `python3 tools/rtl/empreinte.py $W/impl/controller-code.out [--nop K | --flip K B]`, code 1 s'il est refusé, 2 si les arguments sont invalides. `mutate.sh tri [LISTE]` reprend le seul contrôle statique.

`mutate.sh` sort avec le code 1 si un défaut du code source n'est pas détecté, ou si un binaire modifié n'est ni détecté ni équivalent.

## Limites
- Simulation RTL : aucun essai sur carte, ni fréquence ni temps réel mesurés.
- Test, pas preuve : la conformité du binaire n'est établie que sur les cas exécutés. Le théorème sur le binaire (`ctl_step_binary`) porte sur la sémantique riscv-coq ; aucun théorème ne le compose avec la correction du processeur.
- Entrées dans les hypothèses seulement ; hors de l'invariant, le comportement n'est pas testé.
- Capteurs, actionneurs et plante sont absents : les entrées sont écrites en mémoire par le harnais.
- Hors périmètre des binaires modifiés : les bits non tirés (200 sur 7 712), les fautes sur plusieurs instructions, la durée d'exécution, le contenu laissé dans les 200 octets de pile.
- Le simulateur, le harnais, l'assembleur d'appel, les scripts de comparaison et `empreinte.py` (outil non prouvé ; pile et arguments supposés alignés et disjoints) sont supposés corrects.
